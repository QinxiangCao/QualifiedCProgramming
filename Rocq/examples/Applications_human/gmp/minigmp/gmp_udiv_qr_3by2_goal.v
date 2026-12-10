From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module gmp_udiv_qr_3by2.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32;  * u32; u32; u32; u32; u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32;  * u32; u32; u32; u32; u32; u32; u32], void)%ctype
  (fun '((_ as q), ((_ as r1), ((_ as r0), ((_ as n2), ((_ as n1), ((_ as n0), ((_ as d1), ((_ as d0), (_ as dinv))))))))) =>
  (“ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)))
  (fun '((_ as q), ((_ as r1), ((_ as r0), ((_ as n2), ((_ as n1), ((_ as n0), ((_ as d1), ((_ as d0), (_ as dinv))))))))) (_ : unit) =>
  (EX (qv: Z)  (rv1: Z)  (rv0: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv1) ”
  &&  “ (rv1 <= UINT_MAX) ”
  &&  “ (0 <= rv0) ”
  &&  “ (rv0 <= UINT_MAX) ”
  &&  “ (((rv1 * UINT_MOD ) + rv0 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qv * ((d1 * UINT_MOD ) + d0 ) ) + (rv1 * UINT_MOD ) ) + rv0 )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r1) # UInt  |-> rv1)
  **  ((r0) # UInt  |-> rv0)))
  F.
End gmp_udiv_qr_3by2.
Module gmp_umul_ppmm.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32; u32; u32], void)%ctype
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) =>
  (((w0) # UInt  |->_)
  **  ((w1) # UInt  |->_)))
  (fun '((_ as w0), ((_ as w1), ((_ as u), (_ as v)))) (_ : unit) =>
  (EX (w0_value: Z)  (w1_value: Z) ,
  “ (((w1_value * UINT_MOD ) + w0_value ) = (u * v )) ”
  &&  ((w0) # UInt  |-> w0_value)
  **  ((w1) # UInt  |-> w1_value)))
  F.
End gmp_umul_ppmm.
End Specs.

Module FnPtrSpec.
Module gmp_udiv_qr_3by2.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_udiv_qr_3by2" ) ) Specs.gmp_udiv_qr_3by2.default.
End gmp_udiv_qr_3by2.
Module gmp_umul_ppmm.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_umul_ppmm" ) ) Specs.gmp_umul_ppmm.default.
End gmp_umul_ppmm.
End FnPtrSpec.

(*----- Function gmp_udiv_qr_3by2 -----*)

Definition gmp_udiv_qr_3by2_safety_wit_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qhat: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (qext = (qhat + 1 ))) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qhat)) (PreH16 : (qhat <= UINT_MAX)) (PreH17 : (1 <= qext)) (PreH18 : (qext <= UINT_MOD)) (PreH19 : (0 <= rpre1)) (PreH20 : (rpre1 <= UINT_MAX)) (PreH21 : (0 <= rpre0)) (PreH22 : (rpre0 <= UINT_MAX)) (PreH23 : (0 <= qlo)) (PreH24 : (qlo <= UINT_MAX)) (PreH25 : (rpre1 < qlo)) (PreH26 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qhat)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_2 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qhat: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (qext = (qhat + 1 ))) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qhat)) (PreH16 : (qhat <= UINT_MAX)) (PreH17 : (1 <= qext)) (PreH18 : (qext <= UINT_MOD)) (PreH19 : (0 <= rpre1)) (PreH20 : (rpre1 <= UINT_MAX)) (PreH21 : (0 <= rpre0)) (PreH22 : (rpre0 <= UINT_MAX)) (PreH23 : (0 <= qlo)) (PreH24 : (qlo <= UINT_MAX)) (PreH25 : (rpre1 >= qlo)) (PreH26 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH27 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qhat)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_3 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qhat: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (qext = (qhat + 1 ))) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qhat)) (PreH16 : (qhat <= UINT_MAX)) (PreH17 : (1 <= qext)) (PreH18 : (qext <= UINT_MOD)) (PreH19 : (0 <= rpre1)) (PreH20 : (rpre1 <= UINT_MAX)) (PreH21 : (0 <= rpre0)) (PreH22 : (rpre0 <= UINT_MAX)) (PreH23 : (0 <= qlo)) (PreH24 : (qlo <= UINT_MAX)) (PreH25 : (rpre1 >= qlo)) (PreH26 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH27 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qhat)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_4 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 < qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 < qlo)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (0 <> (INT_MIN)) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_5 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 < qlo)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition gmp_udiv_qr_3by2_safety_wit_6 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_7 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 < qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition gmp_udiv_qr_3by2_safety_wit_8 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_9 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 < qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition gmp_udiv_qr_3by2_safety_wit_10 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 < qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 < qlo)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (0 <> (INT_MIN)) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_11 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 < qlo)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition gmp_udiv_qr_3by2_safety_wit_12 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_13 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 < qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition gmp_udiv_qr_3by2_safety_wit_14 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_15 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 < qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "qv" ) )) # UInt  |-> qpre)
  **  ((( &( "rv1" ) )) # UInt  |-> rpre1)
  **  ((( &( "rv0" ) )) # UInt  |-> rpre0)
  **  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ False ”
.

Definition gmp_udiv_qr_3by2_safety_wit_16 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid1 > d1)) (PreH2 : (rmid1 >= d1)) (PreH3 : (0 <= n2)) (PreH4 : (n2 <= UINT_MAX)) (PreH5 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH6 : (0 <= n1)) (PreH7 : (n1 <= UINT_MAX)) (PreH8 : (0 <= n0)) (PreH9 : (n0 <= UINT_MAX)) (PreH10 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH11 : (d1 <= UINT_MAX)) (PreH12 : (0 <= d0)) (PreH13 : (d0 <= UINT_MAX)) (PreH14 : (0 <= dinv)) (PreH15 : (dinv <= UINT_MAX)) (PreH16 : (0 <= qmid)) (PreH17 : (qmid <= UINT_MAX)) (PreH18 : (0 <= rmid1)) (PreH19 : (rmid1 <= UINT_MAX)) (PreH20 : (0 <= rmid0)) (PreH21 : (rmid0 <= UINT_MAX)) (PreH22 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH23 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((( &( "qv" ) )) # UInt  |-> qmid)
  **  ((( &( "rv1" ) )) # UInt  |-> rmid1)
  **  ((( &( "rv0" ) )) # UInt  |-> rmid0)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_17 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 <= d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((( &( "qv" ) )) # UInt  |-> qmid)
  **  ((( &( "rv1" ) )) # UInt  |-> rmid1)
  **  ((( &( "rv0" ) )) # UInt  |-> rmid0)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qr_3by2_safety_wit_18 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid0 >= d0)) (PreH3 : (rmid1 <= d1)) (PreH4 : (rmid1 >= d1)) (PreH5 : (0 <= n2)) (PreH6 : (n2 <= UINT_MAX)) (PreH7 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 <= UINT_MAX)) (PreH10 : (0 <= n0)) (PreH11 : (n0 <= UINT_MAX)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH13 : (d1 <= UINT_MAX)) (PreH14 : (0 <= d0)) (PreH15 : (d0 <= UINT_MAX)) (PreH16 : (0 <= dinv)) (PreH17 : (dinv <= UINT_MAX)) (PreH18 : (0 <= qmid)) (PreH19 : (qmid <= UINT_MAX)) (PreH20 : (0 <= rmid1)) (PreH21 : (rmid1 <= UINT_MAX)) (PreH22 : (0 <= rmid0)) (PreH23 : (rmid0 <= UINT_MAX)) (PreH24 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH25 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits ((qmid + 1 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> rmid1)
  **  ((( &( "rv0" ) )) # UInt  |-> rmid0)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (rmid0 - d0 ))
|--
  “ False ”
.

Definition gmp_udiv_qr_3by2_entail_wit_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 <= UINT_MAX)) (PreH6 : (0 <= n0)) (PreH7 : (n0 <= UINT_MAX)) (PreH8 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH16 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "q0" ) )) # UInt  |-> w0_value)
  **  ((( &( "qv" ) )) # UInt  |-> w1_value)
  **  ((( &( "rv0" ) )) # UInt  |->_)
  **  ((( &( "rv1" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "q0" ) )) # UInt  |-> w0_value)
  **  ((( &( "qv" ) )) # UInt  |-> w1_value)
  **  ((( &( "rv0" ) )) # UInt  |->_)
  **  ((( &( "rv1" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_2 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w0_value)) (PreH2 : (w0_value <= UINT_MAX)) (PreH3 : (w1_value <= UINT_MAX)) (PreH4 : (dinv >= 0)) (PreH5 : (d0 >= 0)) (PreH6 : (d1 >= 0)) (PreH7 : (n0 >= 0)) (PreH8 : (n1 >= 0)) (PreH9 : (n2 >= 0)) (PreH10 : (w1_value >= 0)) (PreH11 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH12 : (0 <= n2)) (PreH13 : (n2 <= UINT_MAX)) (PreH14 : (0 <= n1)) (PreH15 : (n1 <= UINT_MAX)) (PreH16 : (0 <= n0)) (PreH17 : (n0 <= UINT_MAX)) (PreH18 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH19 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH20 : (d1 <= UINT_MAX)) (PreH21 : (0 <= d0)) (PreH22 : (d0 <= UINT_MAX)) (PreH23 : (0 <= dinv)) (PreH24 : (dinv <= UINT_MAX)) (PreH25 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "q0" ) )) # UInt  |-> w0_value)
  **  ((( &( "qv" ) )) # UInt  |-> w1_value)
  **  ((( &( "rv0" ) )) # UInt  |->_)
  **  ((( &( "rv1" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "qv" ) )) # UInt  |-> w1_value)
  **  ((( &( "q0" ) )) # UInt  |-> w0_value)
  **  ((( &( "rv0" ) )) # UInt  |->_)
  **  ((( &( "rv1" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_3_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) ))) (PreH2 : (n0 >= d0)) (PreH3 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (w1_value <= UINT_MAX)) (PreH10 : (dinv >= 0)) (PreH11 : (d0 >= 0)) (PreH12 : (d1 >= 0)) (PreH13 : (n0 >= 0)) (PreH14 : (n1 >= 0)) (PreH15 : (n2 >= 0)) (PreH16 : (w1_value >= 0)) (PreH17 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH18 : (0 <= n2)) (PreH19 : (n2 <= UINT_MAX)) (PreH20 : (0 <= n1)) (PreH21 : (n1 <= UINT_MAX)) (PreH22 : (0 <= n0)) (PreH23 : (n0 <= UINT_MAX)) (PreH24 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH25 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH26 : (d1 <= UINT_MAX)) (PreH27 : (0 <= d0)) (PreH28 : (d0 <= UINT_MAX)) (PreH29 : (0 <= dinv)) (PreH30 : (dinv <= UINT_MAX)) (PreH31 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH32 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w0_value_2) ”
  &&  “ (w0_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0) ”
  &&  “ (w1_value_2 >= 0) ”
  &&  “ (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) ”
  &&  “ (n0 >= d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_3_2 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) ))) (PreH2 : (n0 < d0)) (PreH3 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (w1_value <= UINT_MAX)) (PreH10 : (dinv >= 0)) (PreH11 : (d0 >= 0)) (PreH12 : (d1 >= 0)) (PreH13 : (n0 >= 0)) (PreH14 : (n1 >= 0)) (PreH15 : (n2 >= 0)) (PreH16 : (w1_value >= 0)) (PreH17 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH18 : (0 <= n2)) (PreH19 : (n2 <= UINT_MAX)) (PreH20 : (0 <= n1)) (PreH21 : (n1 <= UINT_MAX)) (PreH22 : (0 <= n0)) (PreH23 : (n0 <= UINT_MAX)) (PreH24 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH25 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH26 : (d1 <= UINT_MAX)) (PreH27 : (0 <= d0)) (PreH28 : (d0 <= UINT_MAX)) (PreH29 : (0 <= dinv)) (PreH30 : (dinv <= UINT_MAX)) (PreH31 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH32 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w0_value_2) ”
  &&  “ (w0_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0) ”
  &&  “ (w1_value_2 >= 0) ”
  &&  “ (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) ”
  &&  “ (n0 < d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_3_3 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) ))) (PreH2 : (n0 >= d0)) (PreH3 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (w1_value <= UINT_MAX)) (PreH10 : (dinv >= 0)) (PreH11 : (d0 >= 0)) (PreH12 : (d1 >= 0)) (PreH13 : (n0 >= 0)) (PreH14 : (n1 >= 0)) (PreH15 : (n2 >= 0)) (PreH16 : (w1_value >= 0)) (PreH17 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH18 : (0 <= n2)) (PreH19 : (n2 <= UINT_MAX)) (PreH20 : (0 <= n1)) (PreH21 : (n1 <= UINT_MAX)) (PreH22 : (0 <= n0)) (PreH23 : (n0 <= UINT_MAX)) (PreH24 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH25 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH26 : (d1 <= UINT_MAX)) (PreH27 : (0 <= d0)) (PreH28 : (d0 <= UINT_MAX)) (PreH29 : (0 <= dinv)) (PreH30 : (dinv <= UINT_MAX)) (PreH31 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH32 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w0_value_2) ”
  &&  “ (w0_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0) ”
  &&  “ (w1_value_2 >= 0) ”
  &&  “ (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) ”
  &&  “ (n0 >= d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_3_4 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) ))) (PreH2 : (n0 < d0)) (PreH3 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (w1_value <= UINT_MAX)) (PreH10 : (dinv >= 0)) (PreH11 : (d0 >= 0)) (PreH12 : (d1 >= 0)) (PreH13 : (n0 >= 0)) (PreH14 : (n1 >= 0)) (PreH15 : (n2 >= 0)) (PreH16 : (w1_value >= 0)) (PreH17 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH18 : (0 <= n2)) (PreH19 : (n2 <= UINT_MAX)) (PreH20 : (0 <= n1)) (PreH21 : (n1 <= UINT_MAX)) (PreH22 : (0 <= n0)) (PreH23 : (n0 <= UINT_MAX)) (PreH24 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH25 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH26 : (d1 <= UINT_MAX)) (PreH27 : (0 <= d0)) (PreH28 : (d0 <= UINT_MAX)) (PreH29 : (0 <= dinv)) (PreH30 : (dinv <= UINT_MAX)) (PreH31 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH32 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w0_value_2) ”
  &&  “ (w0_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0) ”
  &&  “ (w1_value_2 >= 0) ”
  &&  “ (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) ”
  &&  “ (n0 < d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_4_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : (0 <= w0_value_2)) (PreH2 : (w0_value_2 <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX)) (PreH4 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH5 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH6 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX)) (PreH7 : (w1_value_2 <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0)) (PreH9 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH10 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH11 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0)) (PreH12 : (w1_value_2 >= 0)) (PreH13 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) ))) (PreH14 : (n0 >= d0)) (PreH15 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH16 : (0 <= w1_value)) (PreH17 : (w1_value <= UINT_MAX)) (PreH18 : (w0_value >= 0)) (PreH19 : (0 <= w0_value)) (PreH20 : (w0_value <= UINT_MAX)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (dinv >= 0)) (PreH23 : (d0 >= 0)) (PreH24 : (d1 >= 0)) (PreH25 : (n0 >= 0)) (PreH26 : (n1 >= 0)) (PreH27 : (n2 >= 0)) (PreH28 : (w1_value >= 0)) (PreH29 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH30 : (0 <= n2)) (PreH31 : (n2 <= UINT_MAX)) (PreH32 : (0 <= n1)) (PreH33 : (n1 <= UINT_MAX)) (PreH34 : (0 <= n0)) (PreH35 : (n0 <= UINT_MAX)) (PreH36 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH37 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH38 : (d1 <= UINT_MAX)) (PreH39 : (0 <= d0)) (PreH40 : (d0 <= UINT_MAX)) (PreH41 : (0 <= dinv)) (PreH42 : (dinv <= UINT_MAX)) (PreH43 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH44 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w1_value_2) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ (w0_value_2 >= 0) ”
  &&  “ (0 <= w0_value_2) ”
  &&  “ (w0_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0) ”
  &&  “ (w1_value_2 >= 0) ”
  &&  “ (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) ”
  &&  “ (n0 >= d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_4_2 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : (0 <= w0_value_2)) (PreH2 : (w0_value_2 <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX)) (PreH4 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH5 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH6 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX)) (PreH7 : (w1_value_2 <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0)) (PreH9 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH10 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH11 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0)) (PreH12 : (w1_value_2 >= 0)) (PreH13 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) ))) (PreH14 : (n0 < d0)) (PreH15 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH16 : (0 <= w1_value)) (PreH17 : (w1_value <= UINT_MAX)) (PreH18 : (w0_value >= 0)) (PreH19 : (0 <= w0_value)) (PreH20 : (w0_value <= UINT_MAX)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (dinv >= 0)) (PreH23 : (d0 >= 0)) (PreH24 : (d1 >= 0)) (PreH25 : (n0 >= 0)) (PreH26 : (n1 >= 0)) (PreH27 : (n2 >= 0)) (PreH28 : (w1_value >= 0)) (PreH29 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH30 : (0 <= n2)) (PreH31 : (n2 <= UINT_MAX)) (PreH32 : (0 <= n1)) (PreH33 : (n1 <= UINT_MAX)) (PreH34 : (0 <= n0)) (PreH35 : (n0 <= UINT_MAX)) (PreH36 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH37 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH38 : (d1 <= UINT_MAX)) (PreH39 : (0 <= d0)) (PreH40 : (d0 <= UINT_MAX)) (PreH41 : (0 <= dinv)) (PreH42 : (dinv <= UINT_MAX)) (PreH43 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH44 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w1_value_2) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ (w0_value_2 >= 0) ”
  &&  “ (0 <= w0_value_2) ”
  &&  “ (w0_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0) ”
  &&  “ (w1_value_2 >= 0) ”
  &&  “ (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) ”
  &&  “ (n0 < d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_4_3 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : (0 <= w0_value_2)) (PreH2 : (w0_value_2 <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX)) (PreH4 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH5 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH6 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX)) (PreH7 : (w1_value_2 <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0)) (PreH9 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH10 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH11 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0)) (PreH12 : (w1_value_2 >= 0)) (PreH13 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) ))) (PreH14 : (n0 >= d0)) (PreH15 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH16 : (0 <= w1_value)) (PreH17 : (w1_value <= UINT_MAX)) (PreH18 : (w0_value >= 0)) (PreH19 : (0 <= w0_value)) (PreH20 : (w0_value <= UINT_MAX)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (dinv >= 0)) (PreH23 : (d0 >= 0)) (PreH24 : (d1 >= 0)) (PreH25 : (n0 >= 0)) (PreH26 : (n1 >= 0)) (PreH27 : (n2 >= 0)) (PreH28 : (w1_value >= 0)) (PreH29 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH30 : (0 <= n2)) (PreH31 : (n2 <= UINT_MAX)) (PreH32 : (0 <= n1)) (PreH33 : (n1 <= UINT_MAX)) (PreH34 : (0 <= n0)) (PreH35 : (n0 <= UINT_MAX)) (PreH36 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH37 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH38 : (d1 <= UINT_MAX)) (PreH39 : (0 <= d0)) (PreH40 : (d0 <= UINT_MAX)) (PreH41 : (0 <= dinv)) (PreH42 : (dinv <= UINT_MAX)) (PreH43 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH44 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w1_value_2) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ (w0_value_2 >= 0) ”
  &&  “ (0 <= w0_value_2) ”
  &&  “ (w0_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0) ”
  &&  “ (w1_value_2 >= 0) ”
  &&  “ (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) ”
  &&  “ (n0 >= d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_4_4 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : (0 <= w0_value_2)) (PreH2 : (w0_value_2 <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX)) (PreH4 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH5 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH6 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX)) (PreH7 : (w1_value_2 <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0)) (PreH9 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH10 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH11 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0)) (PreH12 : (w1_value_2 >= 0)) (PreH13 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) ))) (PreH14 : (n0 < d0)) (PreH15 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH16 : (0 <= w1_value)) (PreH17 : (w1_value <= UINT_MAX)) (PreH18 : (w0_value >= 0)) (PreH19 : (0 <= w0_value)) (PreH20 : (w0_value <= UINT_MAX)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (dinv >= 0)) (PreH23 : (d0 >= 0)) (PreH24 : (d1 >= 0)) (PreH25 : (n0 >= 0)) (PreH26 : (n1 >= 0)) (PreH27 : (n2 >= 0)) (PreH28 : (w1_value >= 0)) (PreH29 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH30 : (0 <= n2)) (PreH31 : (n2 <= UINT_MAX)) (PreH32 : (0 <= n1)) (PreH33 : (n1 <= UINT_MAX)) (PreH34 : (0 <= n0)) (PreH35 : (n0 <= UINT_MAX)) (PreH36 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH37 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH38 : (d1 <= UINT_MAX)) (PreH39 : (0 <= d0)) (PreH40 : (d0 <= UINT_MAX)) (PreH41 : (0 <= dinv)) (PreH42 : (dinv <= UINT_MAX)) (PreH43 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH44 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= w1_value_2) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ (w0_value_2 >= 0) ”
  &&  “ (0 <= w0_value_2) ”
  &&  “ (w0_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (w1_value_2 <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0) ”
  &&  “ (w1_value_2 >= 0) ”
  &&  “ (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) ”
  &&  “ (n0 < d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "qv" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)))
  **  ((( &( "q0" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + n1 )) (32)))
  **  ((( &( "rv0" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "rv1" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((n0 - d0 )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r1" ) )) # Ptr  |-> r1)
  **  ((( &( "r0" ) )) # Ptr  |-> r0)
  **  ((( &( "n2" ) )) # UInt  |-> n2)
  **  ((( &( "n1" ) )) # UInt  |-> n1)
  **  ((( &( "n0" ) )) # UInt  |-> n0)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "dinv" ) )) # UInt  |-> dinv)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_5_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= w0_value_2)) (PreH2 : (0 <= w1_value_2)) (PreH3 : (w1_value_2 <= UINT_MAX)) (PreH4 : (w0_value_2 >= 0)) (PreH5 : (0 <= w0_value_2)) (PreH6 : (w0_value_2 <= UINT_MAX)) (PreH7 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH9 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH10 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX)) (PreH11 : (w1_value_2 <= UINT_MAX)) (PreH12 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0)) (PreH13 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH14 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH15 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0)) (PreH16 : (w1_value_2 >= 0)) (PreH17 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) ))) (PreH18 : (n0 >= d0)) (PreH19 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH20 : (0 <= w1_value)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (w0_value >= 0)) (PreH23 : (0 <= w0_value)) (PreH24 : (w0_value <= UINT_MAX)) (PreH25 : (w1_value <= UINT_MAX)) (PreH26 : (dinv >= 0)) (PreH27 : (d0 >= 0)) (PreH28 : (d1 >= 0)) (PreH29 : (n0 >= 0)) (PreH30 : (n1 >= 0)) (PreH31 : (n2 >= 0)) (PreH32 : (w1_value >= 0)) (PreH33 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH34 : (0 <= n2)) (PreH35 : (n2 <= UINT_MAX)) (PreH36 : (0 <= n1)) (PreH37 : (n1 <= UINT_MAX)) (PreH38 : (0 <= n0)) (PreH39 : (n0 <= UINT_MAX)) (PreH40 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH41 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH42 : (d1 <= UINT_MAX)) (PreH43 : (0 <= d0)) (PreH44 : (d0 <= UINT_MAX)) (PreH45 : (0 <= dinv)) (PreH46 : (dinv <= UINT_MAX)) (PreH47 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH48 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)))
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) < (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_5_2 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : ((unsigned_last_nbits ((n0 - d0 )) (32)) < w0_value_2)) (PreH2 : (0 <= w1_value_2)) (PreH3 : (w1_value_2 <= UINT_MAX)) (PreH4 : (w0_value_2 >= 0)) (PreH5 : (0 <= w0_value_2)) (PreH6 : (w0_value_2 <= UINT_MAX)) (PreH7 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH9 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH10 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX)) (PreH11 : (w1_value_2 <= UINT_MAX)) (PreH12 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0)) (PreH13 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH14 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH15 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0)) (PreH16 : (w1_value_2 >= 0)) (PreH17 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) ))) (PreH18 : (n0 >= d0)) (PreH19 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH20 : (0 <= w1_value)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (w0_value >= 0)) (PreH23 : (0 <= w0_value)) (PreH24 : (w0_value <= UINT_MAX)) (PreH25 : (w1_value <= UINT_MAX)) (PreH26 : (dinv >= 0)) (PreH27 : (d0 >= 0)) (PreH28 : (d1 >= 0)) (PreH29 : (n0 >= 0)) (PreH30 : (n1 >= 0)) (PreH31 : (n2 >= 0)) (PreH32 : (w1_value >= 0)) (PreH33 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH34 : (0 <= n2)) (PreH35 : (n2 <= UINT_MAX)) (PreH36 : (0 <= n1)) (PreH37 : (n1 <= UINT_MAX)) (PreH38 : (0 <= n0)) (PreH39 : (n0 <= UINT_MAX)) (PreH40 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH41 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH42 : (d1 <= UINT_MAX)) (PreH43 : (0 <= d0)) (PreH44 : (d0 <= UINT_MAX)) (PreH45 : (0 <= dinv)) (PreH46 : (dinv <= UINT_MAX)) (PreH47 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH48 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)))
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) < (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_5_3 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= w0_value_2)) (PreH2 : (0 <= w1_value_2)) (PreH3 : (w1_value_2 <= UINT_MAX)) (PreH4 : (w0_value_2 >= 0)) (PreH5 : (0 <= w0_value_2)) (PreH6 : (w0_value_2 <= UINT_MAX)) (PreH7 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH9 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH10 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX)) (PreH11 : (w1_value_2 <= UINT_MAX)) (PreH12 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0)) (PreH13 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH14 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH15 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0)) (PreH16 : (w1_value_2 >= 0)) (PreH17 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) ))) (PreH18 : (n0 < d0)) (PreH19 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH20 : (0 <= w1_value)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (w0_value >= 0)) (PreH23 : (0 <= w0_value)) (PreH24 : (w0_value <= UINT_MAX)) (PreH25 : (w1_value <= UINT_MAX)) (PreH26 : (dinv >= 0)) (PreH27 : (d0 >= 0)) (PreH28 : (d1 >= 0)) (PreH29 : (n0 >= 0)) (PreH30 : (n1 >= 0)) (PreH31 : (n2 >= 0)) (PreH32 : (w1_value >= 0)) (PreH33 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH34 : (0 <= n2)) (PreH35 : (n2 <= UINT_MAX)) (PreH36 : (0 <= n1)) (PreH37 : (n1 <= UINT_MAX)) (PreH38 : (0 <= n0)) (PreH39 : (n0 <= UINT_MAX)) (PreH40 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH41 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH42 : (d1 <= UINT_MAX)) (PreH43 : (0 <= d0)) (PreH44 : (d0 <= UINT_MAX)) (PreH45 : (0 <= dinv)) (PreH46 : (dinv <= UINT_MAX)) (PreH47 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH48 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)))
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) < (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_5_4 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : ((unsigned_last_nbits ((n0 - d0 )) (32)) < w0_value_2)) (PreH2 : (0 <= w1_value_2)) (PreH3 : (w1_value_2 <= UINT_MAX)) (PreH4 : (w0_value_2 >= 0)) (PreH5 : (0 <= w0_value_2)) (PreH6 : (w0_value_2 <= UINT_MAX)) (PreH7 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH9 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH10 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX)) (PreH11 : (w1_value_2 <= UINT_MAX)) (PreH12 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0)) (PreH13 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH14 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH15 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) >= 0)) (PreH16 : (w1_value_2 >= 0)) (PreH17 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) ))) (PreH18 : (n0 < d0)) (PreH19 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH20 : (0 <= w1_value)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (w0_value >= 0)) (PreH23 : (0 <= w0_value)) (PreH24 : (w0_value <= UINT_MAX)) (PreH25 : (w1_value <= UINT_MAX)) (PreH26 : (dinv >= 0)) (PreH27 : (d0 >= 0)) (PreH28 : (d1 >= 0)) (PreH29 : (n0 >= 0)) (PreH30 : (n1 >= 0)) (PreH31 : (n2 >= 0)) (PreH32 : (w1_value >= 0)) (PreH33 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH34 : (0 <= n2)) (PreH35 : (n2 <= UINT_MAX)) (PreH36 : (0 <= n1)) (PreH37 : (n1 <= UINT_MAX)) (PreH38 : (0 <= n0)) (PreH39 : (n0 <= UINT_MAX)) (PreH40 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH41 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH42 : (d1 <= UINT_MAX)) (PreH43 : (0 <= d0)) (PreH44 : (d0 <= UINT_MAX)) (PreH45 : (0 <= dinv)) (PreH46 : (dinv <= UINT_MAX)) (PreH47 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH48 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)))
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) < (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 0 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_5_5 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= w0_value_2)) (PreH2 : (0 <= w1_value_2)) (PreH3 : (w1_value_2 <= UINT_MAX)) (PreH4 : (w0_value_2 >= 0)) (PreH5 : (0 <= w0_value_2)) (PreH6 : (w0_value_2 <= UINT_MAX)) (PreH7 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH9 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH10 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX)) (PreH11 : (w1_value_2 <= UINT_MAX)) (PreH12 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0)) (PreH13 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH14 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH15 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0)) (PreH16 : (w1_value_2 >= 0)) (PreH17 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) ))) (PreH18 : (n0 >= d0)) (PreH19 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH20 : (0 <= w1_value)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (w0_value >= 0)) (PreH23 : (0 <= w0_value)) (PreH24 : (w0_value <= UINT_MAX)) (PreH25 : (w1_value <= UINT_MAX)) (PreH26 : (dinv >= 0)) (PreH27 : (d0 >= 0)) (PreH28 : (d1 >= 0)) (PreH29 : (n0 >= 0)) (PreH30 : (n1 >= 0)) (PreH31 : (n2 >= 0)) (PreH32 : (w1_value >= 0)) (PreH33 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH34 : (0 <= n2)) (PreH35 : (n2 <= UINT_MAX)) (PreH36 : (0 <= n1)) (PreH37 : (n1 <= UINT_MAX)) (PreH38 : (0 <= n0)) (PreH39 : (n0 <= UINT_MAX)) (PreH40 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH41 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH42 : (d1 <= UINT_MAX)) (PreH43 : (0 <= d0)) (PreH44 : (d0 <= UINT_MAX)) (PreH45 : (0 <= dinv)) (PreH46 : (dinv <= UINT_MAX)) (PreH47 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH48 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)))
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) < (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_5_6 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : ((unsigned_last_nbits ((n0 - d0 )) (32)) < w0_value_2)) (PreH2 : (0 <= w1_value_2)) (PreH3 : (w1_value_2 <= UINT_MAX)) (PreH4 : (w0_value_2 >= 0)) (PreH5 : (0 <= w0_value_2)) (PreH6 : (w0_value_2 <= UINT_MAX)) (PreH7 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH9 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH10 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX)) (PreH11 : (w1_value_2 <= UINT_MAX)) (PreH12 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) >= 0)) (PreH13 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH14 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH15 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0)) (PreH16 : (w1_value_2 >= 0)) (PreH17 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) ))) (PreH18 : (n0 >= d0)) (PreH19 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH20 : (0 <= w1_value)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (w0_value >= 0)) (PreH23 : (0 <= w0_value)) (PreH24 : (w0_value <= UINT_MAX)) (PreH25 : (w1_value <= UINT_MAX)) (PreH26 : (dinv >= 0)) (PreH27 : (d0 >= 0)) (PreH28 : (d1 >= 0)) (PreH29 : (n0 >= 0)) (PreH30 : (n1 >= 0)) (PreH31 : (n2 >= 0)) (PreH32 : (w1_value >= 0)) (PreH33 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH34 : (0 <= n2)) (PreH35 : (n2 <= UINT_MAX)) (PreH36 : (0 <= n1)) (PreH37 : (n1 <= UINT_MAX)) (PreH38 : (0 <= n0)) (PreH39 : (n0 <= UINT_MAX)) (PreH40 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH41 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH42 : (d1 <= UINT_MAX)) (PreH43 : (0 <= d0)) (PreH44 : (d0 <= UINT_MAX)) (PreH45 : (0 <= dinv)) (PreH46 : (dinv <= UINT_MAX)) (PreH47 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH48 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)))
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) < (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 0 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_5_7 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= w0_value_2)) (PreH2 : (0 <= w1_value_2)) (PreH3 : (w1_value_2 <= UINT_MAX)) (PreH4 : (w0_value_2 >= 0)) (PreH5 : (0 <= w0_value_2)) (PreH6 : (w0_value_2 <= UINT_MAX)) (PreH7 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH9 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH10 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX)) (PreH11 : (w1_value_2 <= UINT_MAX)) (PreH12 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0)) (PreH13 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH14 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH15 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0)) (PreH16 : (w1_value_2 >= 0)) (PreH17 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) ))) (PreH18 : (n0 < d0)) (PreH19 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH20 : (0 <= w1_value)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (w0_value >= 0)) (PreH23 : (0 <= w0_value)) (PreH24 : (w0_value <= UINT_MAX)) (PreH25 : (w1_value <= UINT_MAX)) (PreH26 : (dinv >= 0)) (PreH27 : (d0 >= 0)) (PreH28 : (d1 >= 0)) (PreH29 : (n0 >= 0)) (PreH30 : (n1 >= 0)) (PreH31 : (n2 >= 0)) (PreH32 : (w1_value >= 0)) (PreH33 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH34 : (0 <= n2)) (PreH35 : (n2 <= UINT_MAX)) (PreH36 : (0 <= n1)) (PreH37 : (n1 <= UINT_MAX)) (PreH38 : (0 <= n0)) (PreH39 : (n0 <= UINT_MAX)) (PreH40 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH41 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH42 : (d1 <= UINT_MAX)) (PreH43 : (0 <= d0)) (PreH44 : (d0 <= UINT_MAX)) (PreH45 : (0 <= dinv)) (PreH46 : (dinv <= UINT_MAX)) (PreH47 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH48 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)))
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) < (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_5_8 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z) (w0_value_2: Z) (w1_value_2: Z)  (PreH1 : ((unsigned_last_nbits ((n0 - d0 )) (32)) < w0_value_2)) (PreH2 : (0 <= w1_value_2)) (PreH3 : (w1_value_2 <= UINT_MAX)) (PreH4 : (w0_value_2 >= 0)) (PreH5 : (0 <= w0_value_2)) (PreH6 : (w0_value_2 <= UINT_MAX)) (PreH7 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) <= UINT_MAX)) (PreH8 : ((unsigned_last_nbits ((n0 - d0 )) (32)) <= UINT_MAX)) (PreH9 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX)) (PreH10 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX)) (PreH11 : (w1_value_2 <= UINT_MAX)) (PreH12 : ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) >= 0)) (PreH13 : ((unsigned_last_nbits ((n0 - d0 )) (32)) >= 0)) (PreH14 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= 0)) (PreH15 : ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) >= 0)) (PreH16 : (w1_value_2 >= 0)) (PreH17 : (((w1_value_2 * UINT_MOD ) + w0_value_2 ) = (d0 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) ))) (PreH18 : (n0 < d0)) (PreH19 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH20 : (0 <= w1_value)) (PreH21 : (w1_value <= UINT_MAX)) (PreH22 : (w0_value >= 0)) (PreH23 : (0 <= w0_value)) (PreH24 : (w0_value <= UINT_MAX)) (PreH25 : (w1_value <= UINT_MAX)) (PreH26 : (dinv >= 0)) (PreH27 : (d0 >= 0)) (PreH28 : (d1 >= 0)) (PreH29 : (n0 >= 0)) (PreH30 : (n1 >= 0)) (PreH31 : (n2 >= 0)) (PreH32 : (w1_value >= 0)) (PreH33 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH34 : (0 <= n2)) (PreH35 : (n2 <= UINT_MAX)) (PreH36 : (0 <= n1)) (PreH37 : (n1 <= UINT_MAX)) (PreH38 : (0 <= n0)) (PreH39 : (n0 <= UINT_MAX)) (PreH40 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH41 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH42 : (d1 <= UINT_MAX)) (PreH43 : (0 <= d0)) (PreH44 : (d0 <= UINT_MAX)) (PreH45 : (0 <= dinv)) (PreH46 : (dinv <= UINT_MAX)) (PreH47 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH48 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((( &( "t1" ) )) # UInt  |-> w1_value_2)
  **  ((( &( "t0" ) )) # UInt  |-> w0_value_2)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)))
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) < (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
  ||
  (EX (qext: Z) ,
  “ (qext = ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) + 1 )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext) ”
  &&  “ (qext <= UINT_MOD) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) >= (unsigned_last_nbits ((w0_value + n1 )) (32))) ”
  &&  “ (((((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((n1 - (unsigned_last_nbits ((d1 * (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + n2 )) (32)) + 1 )) (32)) )) (32)) )) (32)) - d1 )) (32)) - 1 )) (32)) - w1_value_2 )) (32)) - 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits (((unsigned_last_nbits ((n0 - d0 )) (32)) - w0_value_2 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "t1" ) )) # UInt  |->_)
  **  ((( &( "t0" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_6_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qhat: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (qext = (qhat + 1 ))) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qhat)) (PreH16 : (qhat <= UINT_MAX)) (PreH17 : (1 <= qext)) (PreH18 : (qext <= UINT_MOD)) (PreH19 : (0 <= rpre1)) (PreH20 : (rpre1 <= UINT_MAX)) (PreH21 : (0 <= rpre0)) (PreH22 : (rpre0 <= UINT_MAX)) (PreH23 : (0 <= qlo)) (PreH24 : (qlo <= UINT_MAX)) (PreH25 : (rpre1 < qlo)) (PreH26 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext_2: Z) ,
  “ (0 < (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ (qext_2 = (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ (rpre1 < qlo) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
  ||
  (EX (qext_2: Z) ,
  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) = 0) ”
  &&  “ (qext_2 = UINT_MOD) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ (rpre1 < qlo) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_6_2 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qhat: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (qext = (qhat + 1 ))) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qhat)) (PreH16 : (qhat <= UINT_MAX)) (PreH17 : (1 <= qext)) (PreH18 : (qext <= UINT_MOD)) (PreH19 : (0 <= rpre1)) (PreH20 : (rpre1 <= UINT_MAX)) (PreH21 : (0 <= rpre0)) (PreH22 : (rpre0 <= UINT_MAX)) (PreH23 : (0 <= qlo)) (PreH24 : (qlo <= UINT_MAX)) (PreH25 : (rpre1 >= qlo)) (PreH26 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH27 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext_2: Z) ,
  “ (0 < (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ (qext_2 = (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ (rpre1 >= qlo) ”
  &&  “ ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
  ||
  (EX (qext_2: Z) ,
  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) = 0) ”
  &&  “ (qext_2 = UINT_MOD) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ (rpre1 >= qlo) ”
  &&  “ ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_6_3 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qhat: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (qext = (qhat + 1 ))) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qhat)) (PreH16 : (qhat <= UINT_MAX)) (PreH17 : (1 <= qext)) (PreH18 : (qext <= UINT_MOD)) (PreH19 : (0 <= rpre1)) (PreH20 : (rpre1 <= UINT_MAX)) (PreH21 : (0 <= rpre0)) (PreH22 : (rpre0 <= UINT_MAX)) (PreH23 : (0 <= qlo)) (PreH24 : (qlo <= UINT_MAX)) (PreH25 : (rpre1 >= qlo)) (PreH26 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH27 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext_2: Z) ,
  “ (0 < (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ (qext_2 = (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ (rpre1 >= qlo) ”
  &&  “ ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
  ||
  (EX (qext_2: Z) ,
  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) = 0) ”
  &&  “ (qext_2 = UINT_MOD) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qhat + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qhat + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ (rpre1 >= qlo) ”
  &&  “ ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_7_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 < qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 < qlo)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  EX (qext_2: Z) ,
  “ (0 < qpre) ”
  &&  “ (qext_2 = qpre) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((-0) = 0) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_7_2 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext_2: Z) ,
  “ (0 < qpre) ”
  &&  “ (qext_2 = qpre) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((-1)) (32)) = 0) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
  ||
  (EX (qext_2: Z) ,
  “ (0 < qpre) ”
  &&  “ (qext_2 = qpre) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((-1)) (32)) = UINT_MAX) ”
  &&  “ ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_7_3 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext_2: Z) ,
  “ (0 < qpre) ”
  &&  “ (qext_2 = qpre) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((-1)) (32)) = 0) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
  ||
  (EX (qext_2: Z) ,
  “ (0 < qpre) ”
  &&  “ (qext_2 = qpre) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((-1)) (32)) = UINT_MAX) ”
  &&  “ ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_7_4 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 < qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 < qlo)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  EX (qext_2: Z) ,
  “ (qpre = 0) ”
  &&  “ (qext_2 = UINT_MOD) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((-0) = 0) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_entail_wit_7_5 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext_2: Z) ,
  “ (qpre = 0) ”
  &&  “ (qext_2 = UINT_MOD) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((-1)) (32)) = 0) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
  ||
  (EX (qext_2: Z) ,
  “ (qpre = 0) ”
  &&  “ (qext_2 = UINT_MOD) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((-1)) (32)) = UINT_MAX) ”
  &&  “ ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2))) ”
  &&  “ (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_7_6 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z)  (PreH1 : (rpre1 >= qlo)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (rpre1 >= qlo)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  (EX (qext_2: Z) ,
  “ (qpre = 0) ”
  &&  “ (qext_2 = UINT_MOD) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((-1)) (32)) = 0) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
  ||
  (EX (qext_2: Z) ,
  “ (qpre = 0) ”
  &&  “ (qext_2 = UINT_MOD) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qpre) ”
  &&  “ (qpre <= UINT_MAX) ”
  &&  “ (1 <= qext_2) ”
  &&  “ (qext_2 <= UINT_MOD) ”
  &&  “ (0 <= rpre1) ”
  &&  “ (rpre1 <= UINT_MAX) ”
  &&  “ (0 <= rpre0) ”
  &&  “ (rpre0 <= UINT_MAX) ”
  &&  “ (0 <= qlo) ”
  &&  “ (qlo <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((-1)) (32)) = UINT_MAX) ”
  &&  “ ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2))) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext_2 * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_1 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (qpre + m )) ”
  &&  “ ((qpre + m ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((qpre + m ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((0 + 0 ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_1_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((0 + 0 ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_1_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_1_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_1_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_1_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_2 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (qpre + m )) ”
  &&  “ ((qpre + m ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((qpre + m ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((0 + 0 ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_2_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((0 + 0 ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_2_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_2_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_2_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_2_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_3 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (qpre + m )) ”
  &&  “ ((qpre + m ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((qpre + m ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((0 + UINT_MAX ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_3_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((0 + UINT_MAX ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_3_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_3_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_3_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_3_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_4 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (qpre + m )) ”
  &&  “ ((qpre + m ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((qpre + m ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((0 + UINT_MAX ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_4_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((0 + UINT_MAX ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_4_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_4_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_4_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_4_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_5 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (qpre + m )) ”
  &&  “ ((qpre + m ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((qpre + m ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((0 + UINT_MAX ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_5_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((0 + UINT_MAX ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_5_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_5_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_5_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_5_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_6 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (qpre + m )) ”
  &&  “ ((qpre + m ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((qpre + m ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((0 + UINT_MAX ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_6_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((0 + UINT_MAX ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_6_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_6_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_6_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_6_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (qpre = 0)) (PreH3 : (qext = UINT_MOD)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_7 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (qpre + m )) ”
  &&  “ ((qpre + m ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((qpre + m ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((qpre + 0 ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_7_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((qpre + 0 ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_7_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_7_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_7_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_7_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 0 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_8 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (qpre + m )) ”
  &&  “ ((qpre + m ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((qpre + m ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((qpre + 0 ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_8_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((qpre + 0 ) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_8_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_8_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((rpre0 + (Z.land 0 d0) )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_8_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_8_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = 0)) (PreH28 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land 0 d1) )) (32)) + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_9 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qpre + m )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qpre + m )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qpre + m )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qpre + UINT_MAX )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_9_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_9_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_9_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_9_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_9_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_9_split_goal_6 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_9_split_goal_7 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((qpre + UINT_MAX )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_10 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qpre + m )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qpre + m )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qpre + m )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qpre + UINT_MAX )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_10_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_10_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_10_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_10_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_10_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_10_split_goal_6 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_10_split_goal_7 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) >= (Z.pow (UINT_MOD) (2)))) (PreH29 : (((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) + (Z.pow (UINT_MOD) (2)) ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((qpre + UINT_MAX )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_11 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qpre + m )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qpre + m )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qpre + m )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qpre + UINT_MAX )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_11_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_11_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_11_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_11_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_11_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 0 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_11_split_goal_6 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_11_split_goal_7 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) >= rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((qpre + UINT_MAX )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_12 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((( &( "q0" ) )) # UInt  |-> qlo)
  **  ((( &( "mask" ) )) # UInt  |-> m)
  **  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qpre + m )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qpre + m )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) <= UINT_MAX) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qpre + m )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land m d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "q0" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  TT && emp 
|--
  “ ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) )) ”
  &&  “ ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) )) ”
  &&  “ (0 <= (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qpre + UINT_MAX )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_8_12_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ) = ((((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_12_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) * UINT_MOD ) + (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)) ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_12_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((rpre0 + (Z.land UINT_MAX d0) )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_12_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_12_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((rpre1 + (Z.land UINT_MAX d1) )) (32)) + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_8_12_split_goal_6 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  ((unsigned_last_nbits ((qpre + UINT_MAX )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_8_12_split_goal_7 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qpre: Z) (qext: Z) (rpre1: Z) (rpre0: Z) (qlo: Z) (m: Z)  (PreH1 : ((unsigned_last_nbits ((rpre0 + (Z.land m d0) )) (32)) < rpre0)) (PreH2 : (0 < qpre)) (PreH3 : (qext = qpre)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qpre)) (PreH18 : (qpre <= UINT_MAX)) (PreH19 : (1 <= qext)) (PreH20 : (qext <= UINT_MOD)) (PreH21 : (0 <= rpre1)) (PreH22 : (rpre1 <= UINT_MAX)) (PreH23 : (0 <= rpre0)) (PreH24 : (rpre0 <= UINT_MAX)) (PreH25 : (0 <= qlo)) (PreH26 : (qlo <= UINT_MAX)) (PreH27 : (m = UINT_MAX)) (PreH28 : ((((rpre1 * UINT_MOD ) + rpre0 ) + ((d1 * UINT_MOD ) + d0 ) ) < (Z.pow (UINT_MOD) (2)))) (PreH29 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qext * ((d1 * UINT_MOD ) + d0 ) ) + (rpre1 * UINT_MOD ) ) + rpre0 ))),
  (0 <= (unsigned_last_nbits ((qpre + UINT_MAX )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_1 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rmid0 - d0 )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qmid + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= ((rmid1 - d1 ) - 0 )) ”
  &&  “ (((rmid1 - d1 ) - 0 ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rmid0 - d0 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rmid0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ (((((rmid1 - d1 ) - 0 ) * UINT_MOD ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 0 ) * UINT_MOD ) ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  TT && emp 
|--
  “ ((((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 0 ) * UINT_MOD ) ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) )) ”
  &&  “ (((((rmid1 - d1 ) - 0 ) * UINT_MOD ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((unsigned_last_nbits ((rmid0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rmid0 - d0 )) (32))) ”
  &&  “ (((rmid1 - d1 ) - 0 ) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qmid + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_9_1_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 0 ) * UINT_MOD ) ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_1_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (((((rmid1 - d1 ) - 0 ) * UINT_MOD ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) ) < ((d1 * UINT_MOD ) + d0 ))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_1_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((unsigned_last_nbits ((rmid0 - d0 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_9_1_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (0 <= (unsigned_last_nbits ((rmid0 - d0 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_1_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (((rmid1 - d1 ) - 0 ) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_9_1_split_goal_6 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_9_1_split_goal_7 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (0 <= (unsigned_last_nbits ((qmid + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_2 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((rmid0 - d0 )) (32)))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qmid + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= ((rmid1 - d1 ) - 1 )) ”
  &&  “ (((rmid1 - d1 ) - 1 ) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rmid0 - d0 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((rmid0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ (((((rmid1 - d1 ) - 1 ) * UINT_MOD ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 1 ) * UINT_MOD ) ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  TT && emp 
|--
  “ ((((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 1 ) * UINT_MOD ) ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) )) ”
  &&  “ (((((rmid1 - d1 ) - 1 ) * UINT_MOD ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((unsigned_last_nbits ((rmid0 - d0 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((rmid0 - d0 )) (32))) ”
  &&  “ (((rmid1 - d1 ) - 1 ) <= UINT_MAX) ”
  &&  “ ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qmid + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_9_2_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 1 ) * UINT_MOD ) ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_2_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (((((rmid1 - d1 ) - 1 ) * UINT_MOD ) + (unsigned_last_nbits ((rmid0 - d0 )) (32)) ) < ((d1 * UINT_MOD ) + d0 ))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_2_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((unsigned_last_nbits ((rmid0 - d0 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_9_2_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (0 <= (unsigned_last_nbits ((rmid0 - d0 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_2_split_goal_5 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (((rmid1 - d1 ) - 1 ) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_9_2_split_goal_6 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_9_2_split_goal_7 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 > d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (0 <= (unsigned_last_nbits ((qmid + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_3 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid0 >= d0)) (PreH3 : (rmid1 <= d1)) (PreH4 : (rmid1 >= d1)) (PreH5 : (0 <= n2)) (PreH6 : (n2 <= UINT_MAX)) (PreH7 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 <= UINT_MAX)) (PreH10 : (0 <= n0)) (PreH11 : (n0 <= UINT_MAX)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH13 : (d1 <= UINT_MAX)) (PreH14 : (0 <= d0)) (PreH15 : (d0 <= UINT_MAX)) (PreH16 : (0 <= dinv)) (PreH17 : (dinv <= UINT_MAX)) (PreH18 : (0 <= qmid)) (PreH19 : (qmid <= UINT_MAX)) (PreH20 : (0 <= rmid1)) (PreH21 : (rmid1 <= UINT_MAX)) (PreH22 : (0 <= rmid0)) (PreH23 : (rmid0 <= UINT_MAX)) (PreH24 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH25 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |-> (rmid0 - d0 ))
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qmid + 1 )) (32))) ”
  &&  “ ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= ((rmid1 - d1 ) - 0 )) ”
  &&  “ (((rmid1 - d1 ) - 0 ) <= UINT_MAX) ”
  &&  “ (0 <= (rmid0 - d0 )) ”
  &&  “ ((rmid0 - d0 ) <= UINT_MAX) ”
  &&  “ (((((rmid1 - d1 ) - 0 ) * UINT_MOD ) + (rmid0 - d0 ) ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 0 ) * UINT_MOD ) ) + (rmid0 - d0 ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
  **  ((( &( "x" ) )) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid0 >= d0)) (PreH3 : (rmid1 <= d1)) (PreH4 : (rmid1 >= d1)) (PreH5 : (0 <= n2)) (PreH6 : (n2 <= UINT_MAX)) (PreH7 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 <= UINT_MAX)) (PreH10 : (0 <= n0)) (PreH11 : (n0 <= UINT_MAX)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH13 : (d1 <= UINT_MAX)) (PreH14 : (0 <= d0)) (PreH15 : (d0 <= UINT_MAX)) (PreH16 : (0 <= dinv)) (PreH17 : (dinv <= UINT_MAX)) (PreH18 : (0 <= qmid)) (PreH19 : (qmid <= UINT_MAX)) (PreH20 : (0 <= rmid1)) (PreH21 : (rmid1 <= UINT_MAX)) (PreH22 : (0 <= rmid0)) (PreH23 : (rmid0 <= UINT_MAX)) (PreH24 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH25 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  TT && emp 
|--
  “ ((((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 0 ) * UINT_MOD ) ) + (rmid0 - d0 ) )) ”
  &&  “ (((((rmid1 - d1 ) - 0 ) * UINT_MOD ) + (rmid0 - d0 ) ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((qmid + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_9_3_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid0 >= d0)) (PreH3 : (rmid1 <= d1)) (PreH4 : (rmid1 >= d1)) (PreH5 : (0 <= n2)) (PreH6 : (n2 <= UINT_MAX)) (PreH7 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 <= UINT_MAX)) (PreH10 : (0 <= n0)) (PreH11 : (n0 <= UINT_MAX)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH13 : (d1 <= UINT_MAX)) (PreH14 : (0 <= d0)) (PreH15 : (d0 <= UINT_MAX)) (PreH16 : (0 <= dinv)) (PreH17 : (dinv <= UINT_MAX)) (PreH18 : (0 <= qmid)) (PreH19 : (qmid <= UINT_MAX)) (PreH20 : (0 <= rmid1)) (PreH21 : (rmid1 <= UINT_MAX)) (PreH22 : (0 <= rmid0)) (PreH23 : (rmid0 <= UINT_MAX)) (PreH24 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH25 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ) = ((((unsigned_last_nbits ((qmid + 1 )) (32)) * ((d1 * UINT_MOD ) + d0 ) ) + (((rmid1 - d1 ) - 0 ) * UINT_MOD ) ) + (rmid0 - d0 ) ))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_3_split_goal_2 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid0 >= d0)) (PreH3 : (rmid1 <= d1)) (PreH4 : (rmid1 >= d1)) (PreH5 : (0 <= n2)) (PreH6 : (n2 <= UINT_MAX)) (PreH7 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 <= UINT_MAX)) (PreH10 : (0 <= n0)) (PreH11 : (n0 <= UINT_MAX)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH13 : (d1 <= UINT_MAX)) (PreH14 : (0 <= d0)) (PreH15 : (d0 <= UINT_MAX)) (PreH16 : (0 <= dinv)) (PreH17 : (dinv <= UINT_MAX)) (PreH18 : (0 <= qmid)) (PreH19 : (qmid <= UINT_MAX)) (PreH20 : (0 <= rmid1)) (PreH21 : (rmid1 <= UINT_MAX)) (PreH22 : (0 <= rmid0)) (PreH23 : (rmid0 <= UINT_MAX)) (PreH24 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH25 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (((((rmid1 - d1 ) - 0 ) * UINT_MOD ) + (rmid0 - d0 ) ) < ((d1 * UINT_MOD ) + d0 ))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_3_split_goal_3 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid0 >= d0)) (PreH3 : (rmid1 <= d1)) (PreH4 : (rmid1 >= d1)) (PreH5 : (0 <= n2)) (PreH6 : (n2 <= UINT_MAX)) (PreH7 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 <= UINT_MAX)) (PreH10 : (0 <= n0)) (PreH11 : (n0 <= UINT_MAX)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH13 : (d1 <= UINT_MAX)) (PreH14 : (0 <= d0)) (PreH15 : (d0 <= UINT_MAX)) (PreH16 : (0 <= dinv)) (PreH17 : (dinv <= UINT_MAX)) (PreH18 : (0 <= qmid)) (PreH19 : (qmid <= UINT_MAX)) (PreH20 : (0 <= rmid1)) (PreH21 : (rmid1 <= UINT_MAX)) (PreH22 : (0 <= rmid0)) (PreH23 : (rmid0 <= UINT_MAX)) (PreH24 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH25 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((unsigned_last_nbits ((qmid + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qr_3by2_entail_wit_9_3_split_goal_4 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 >= d0)) (PreH2 : (rmid0 >= d0)) (PreH3 : (rmid1 <= d1)) (PreH4 : (rmid1 >= d1)) (PreH5 : (0 <= n2)) (PreH6 : (n2 <= UINT_MAX)) (PreH7 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH8 : (0 <= n1)) (PreH9 : (n1 <= UINT_MAX)) (PreH10 : (0 <= n0)) (PreH11 : (n0 <= UINT_MAX)) (PreH12 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH13 : (d1 <= UINT_MAX)) (PreH14 : (0 <= d0)) (PreH15 : (d0 <= UINT_MAX)) (PreH16 : (0 <= dinv)) (PreH17 : (dinv <= UINT_MAX)) (PreH18 : (0 <= qmid)) (PreH19 : (qmid <= UINT_MAX)) (PreH20 : (0 <= rmid1)) (PreH21 : (rmid1 <= UINT_MAX)) (PreH22 : (0 <= rmid0)) (PreH23 : (rmid0 <= UINT_MAX)) (PreH24 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH25 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (0 <= (unsigned_last_nbits ((qmid + 1 )) (32)))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_4 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 <= d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qmid) ”
  &&  “ (qmid <= UINT_MAX) ”
  &&  “ (0 <= rmid1) ”
  &&  “ (rmid1 <= UINT_MAX) ”
  &&  “ (0 <= rmid0) ”
  &&  “ (rmid0 <= UINT_MAX) ”
  &&  “ (((rmid1 * UINT_MOD ) + rmid0 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 <= d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  TT && emp 
|--
  “ (((rmid1 * UINT_MOD ) + rmid0 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_9_4_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid0 < d0)) (PreH2 : (rmid1 <= d1)) (PreH3 : (rmid1 >= d1)) (PreH4 : (0 <= n2)) (PreH5 : (n2 <= UINT_MAX)) (PreH6 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH7 : (0 <= n1)) (PreH8 : (n1 <= UINT_MAX)) (PreH9 : (0 <= n0)) (PreH10 : (n0 <= UINT_MAX)) (PreH11 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH12 : (d1 <= UINT_MAX)) (PreH13 : (0 <= d0)) (PreH14 : (d0 <= UINT_MAX)) (PreH15 : (0 <= dinv)) (PreH16 : (dinv <= UINT_MAX)) (PreH17 : (0 <= qmid)) (PreH18 : (qmid <= UINT_MAX)) (PreH19 : (0 <= rmid1)) (PreH20 : (rmid1 <= UINT_MAX)) (PreH21 : (0 <= rmid0)) (PreH22 : (rmid0 <= UINT_MAX)) (PreH23 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH24 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (((rmid1 * UINT_MOD ) + rmid0 ) < ((d1 * UINT_MOD ) + d0 ))
.

Definition gmp_udiv_qr_3by2_entail_wit_9_5 :=
(
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid1 < d1)) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qmid)) (PreH16 : (qmid <= UINT_MAX)) (PreH17 : (0 <= rmid1)) (PreH18 : (rmid1 <= UINT_MAX)) (PreH19 : (0 <= rmid0)) (PreH20 : (rmid0 <= UINT_MAX)) (PreH21 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH22 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (0 <= qmid) ”
  &&  “ (qmid <= UINT_MAX) ”
  &&  “ (0 <= rmid1) ”
  &&  “ (rmid1 <= UINT_MAX) ”
  &&  “ (0 <= rmid0) ”
  &&  “ (rmid0 <= UINT_MAX) ”
  &&  “ (((rmid1 * UINT_MOD ) + rmid0 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
) \/
(
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid1 < d1)) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qmid)) (PreH16 : (qmid <= UINT_MAX)) (PreH17 : (0 <= rmid1)) (PreH18 : (rmid1 <= UINT_MAX)) (PreH19 : (0 <= rmid0)) (PreH20 : (rmid0 <= UINT_MAX)) (PreH21 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH22 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  TT && emp 
|--
  “ (((rmid1 * UINT_MOD ) + rmid0 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  emp
).

Definition gmp_udiv_qr_3by2_entail_wit_9_5_split_goal_1 :=
forall (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qmid: Z) (rmid1: Z) (rmid0: Z)  (PreH1 : (rmid1 < d1)) (PreH2 : (0 <= n2)) (PreH3 : (n2 <= UINT_MAX)) (PreH4 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH5 : (0 <= n1)) (PreH6 : (n1 <= UINT_MAX)) (PreH7 : (0 <= n0)) (PreH8 : (n0 <= UINT_MAX)) (PreH9 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH10 : (d1 <= UINT_MAX)) (PreH11 : (0 <= d0)) (PreH12 : (d0 <= UINT_MAX)) (PreH13 : (0 <= dinv)) (PreH14 : (dinv <= UINT_MAX)) (PreH15 : (0 <= qmid)) (PreH16 : (qmid <= UINT_MAX)) (PreH17 : (0 <= rmid1)) (PreH18 : (rmid1 <= UINT_MAX)) (PreH19 : (0 <= rmid0)) (PreH20 : (rmid0 <= UINT_MAX)) (PreH21 : (((rmid1 * UINT_MOD ) + rmid0 ) < (2 * ((d1 * UINT_MOD ) + d0 ) ))) (PreH22 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qmid * ((d1 * UINT_MOD ) + d0 ) ) + (rmid1 * UINT_MOD ) ) + rmid0 ))),
  (((rmid1 * UINT_MOD ) + rmid0 ) < ((d1 * UINT_MOD ) + d0 ))
.

Definition gmp_udiv_qr_3by2_return_wit_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (qout: Z) (rv1out: Z) (rv0out: Z)  (PreH1 : (0 <= n2)) (PreH2 : (n2 <= UINT_MAX)) (PreH3 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH4 : (0 <= n1)) (PreH5 : (n1 <= UINT_MAX)) (PreH6 : (0 <= n0)) (PreH7 : (n0 <= UINT_MAX)) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH9 : (d1 <= UINT_MAX)) (PreH10 : (0 <= d0)) (PreH11 : (d0 <= UINT_MAX)) (PreH12 : (0 <= dinv)) (PreH13 : (dinv <= UINT_MAX)) (PreH14 : (0 <= qout)) (PreH15 : (qout <= UINT_MAX)) (PreH16 : (0 <= rv1out)) (PreH17 : (rv1out <= UINT_MAX)) (PreH18 : (0 <= rv0out)) (PreH19 : (rv0out <= UINT_MAX)) (PreH20 : (((rv1out * UINT_MOD ) + rv0out ) < ((d1 * UINT_MOD ) + d0 ))) (PreH21 : ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qout * ((d1 * UINT_MOD ) + d0 ) ) + (rv1out * UINT_MOD ) ) + rv0out ))),
  ((q) # UInt  |-> qout)
  **  ((r1) # UInt  |-> rv1out)
  **  ((r0) # UInt  |-> rv0out)
|--
  EX (qv: Z)  (rv1: Z)  (rv0: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv1) ”
  &&  “ (rv1 <= UINT_MAX) ”
  &&  “ (0 <= rv0) ”
  &&  “ (rv0 <= UINT_MAX) ”
  &&  “ (((rv1 * UINT_MOD ) + rv0 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((((n2 * (Z.pow (UINT_MOD) (2)) ) + (n1 * UINT_MOD ) ) + n0 ) = (((qv * ((d1 * UINT_MOD ) + d0 ) ) + (rv1 * UINT_MOD ) ) + rv0 )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r1) # UInt  |-> rv1)
  **  ((r0) # UInt  |-> rv0)
.

Definition gmp_udiv_qr_3by2_partial_solve_wit_1 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z)  (PreH1 : (0 <= n2)) (PreH2 : (n2 <= UINT_MAX)) (PreH3 : (0 <= n1)) (PreH4 : (n1 <= UINT_MAX)) (PreH5 : (0 <= n0)) (PreH6 : (n0 <= UINT_MAX)) (PreH7 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH8 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH9 : (d1 <= UINT_MAX)) (PreH10 : (0 <= d0)) (PreH11 : (d0 <= UINT_MAX)) (PreH12 : (0 <= dinv)) (PreH13 : (dinv <= UINT_MAX)) (PreH14 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH15 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_partial_solve_wit_2 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (n0 >= d0)) (PreH2 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH3 : (0 <= w1_value)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (w0_value >= 0)) (PreH6 : (0 <= w0_value)) (PreH7 : (w0_value <= UINT_MAX)) (PreH8 : (w1_value <= UINT_MAX)) (PreH9 : (dinv >= 0)) (PreH10 : (d0 >= 0)) (PreH11 : (d1 >= 0)) (PreH12 : (n0 >= 0)) (PreH13 : (n1 >= 0)) (PreH14 : (n2 >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH17 : (0 <= n2)) (PreH18 : (n2 <= UINT_MAX)) (PreH19 : (0 <= n1)) (PreH20 : (n1 <= UINT_MAX)) (PreH21 : (0 <= n0)) (PreH22 : (n0 <= UINT_MAX)) (PreH23 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH24 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH25 : (d1 <= UINT_MAX)) (PreH26 : (0 <= d0)) (PreH27 : (d0 <= UINT_MAX)) (PreH28 : (0 <= dinv)) (PreH29 : (dinv <= UINT_MAX)) (PreH30 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH31 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (n0 >= d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_partial_solve_wit_3 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (n0 < d0)) (PreH2 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value)) (PreH3 : (0 <= w1_value)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (w0_value >= 0)) (PreH6 : (0 <= w0_value)) (PreH7 : (w0_value <= UINT_MAX)) (PreH8 : (w1_value <= UINT_MAX)) (PreH9 : (dinv >= 0)) (PreH10 : (d0 >= 0)) (PreH11 : (d1 >= 0)) (PreH12 : (n0 >= 0)) (PreH13 : (n1 >= 0)) (PreH14 : (n2 >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH17 : (0 <= n2)) (PreH18 : (n2 <= UINT_MAX)) (PreH19 : (0 <= n1)) (PreH20 : (n1 <= UINT_MAX)) (PreH21 : (0 <= n0)) (PreH22 : (n0 <= UINT_MAX)) (PreH23 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH24 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH25 : (d1 <= UINT_MAX)) (PreH26 : (0 <= d0)) (PreH27 : (d0 <= UINT_MAX)) (PreH28 : (0 <= dinv)) (PreH29 : (dinv <= UINT_MAX)) (PreH30 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH31 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (n0 < d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) >= w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_partial_solve_wit_4 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (n0 >= d0)) (PreH2 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH3 : (0 <= w1_value)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (w0_value >= 0)) (PreH6 : (0 <= w0_value)) (PreH7 : (w0_value <= UINT_MAX)) (PreH8 : (w1_value <= UINT_MAX)) (PreH9 : (dinv >= 0)) (PreH10 : (d0 >= 0)) (PreH11 : (d1 >= 0)) (PreH12 : (n0 >= 0)) (PreH13 : (n1 >= 0)) (PreH14 : (n2 >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH17 : (0 <= n2)) (PreH18 : (n2 <= UINT_MAX)) (PreH19 : (0 <= n1)) (PreH20 : (n1 <= UINT_MAX)) (PreH21 : (0 <= n0)) (PreH22 : (n0 <= UINT_MAX)) (PreH23 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH24 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH25 : (d1 <= UINT_MAX)) (PreH26 : (0 <= d0)) (PreH27 : (d0 <= UINT_MAX)) (PreH28 : (0 <= dinv)) (PreH29 : (dinv <= UINT_MAX)) (PreH30 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH31 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (n0 >= d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Definition gmp_udiv_qr_3by2_partial_solve_wit_5 :=
forall (q: Z) (r1: Z) (r0: Z) (n2: Z) (n1: Z) (n0: Z) (d1: Z) (d0: Z) (dinv: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (n0 < d0)) (PreH2 : ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value)) (PreH3 : (0 <= w1_value)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (w0_value >= 0)) (PreH6 : (0 <= w0_value)) (PreH7 : (w0_value <= UINT_MAX)) (PreH8 : (w1_value <= UINT_MAX)) (PreH9 : (dinv >= 0)) (PreH10 : (d0 >= 0)) (PreH11 : (d1 >= 0)) (PreH12 : (n0 >= 0)) (PreH13 : (n1 >= 0)) (PreH14 : (n2 >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv ))) (PreH17 : (0 <= n2)) (PreH18 : (n2 <= UINT_MAX)) (PreH19 : (0 <= n1)) (PreH20 : (n1 <= UINT_MAX)) (PreH21 : (0 <= n0)) (PreH22 : (n0 <= UINT_MAX)) (PreH23 : (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 ))) (PreH24 : ((UINT_MOD ÷ 2 ) <= d1)) (PreH25 : (d1 <= UINT_MAX)) (PreH26 : (0 <= d0)) (PreH27 : (d0 <= UINT_MAX)) (PreH28 : (0 <= dinv)) (PreH29 : (dinv <= UINT_MAX)) (PreH30 : (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH31 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) ))),
  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
|--
  “ (n0 < d0) ”
  &&  “ ((unsigned_last_nbits ((w0_value + n1 )) (32)) < w0_value) ”
  &&  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (dinv >= 0) ”
  &&  “ (d0 >= 0) ”
  &&  “ (d1 >= 0) ”
  &&  “ (n0 >= 0) ”
  &&  “ (n1 >= 0) ”
  &&  “ (n2 >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (n2 * dinv )) ”
  &&  “ (0 <= n2) ”
  &&  “ (n2 <= UINT_MAX) ”
  &&  “ (0 <= n1) ”
  &&  “ (n1 <= UINT_MAX) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 <= UINT_MAX) ”
  &&  “ (((n2 * UINT_MOD ) + n1 ) < ((d1 * UINT_MOD ) + d0 )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= dinv) ”
  &&  “ (dinv <= UINT_MAX) ”
  &&  “ (((dinv + UINT_MOD ) * ((UINT_MOD * d1 ) + d0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((dinv + UINT_MOD ) + 1 ) * ((UINT_MOD * d1 ) + d0 ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r1) # UInt  |->_)
  **  ((r0) # UInt  |->_)
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_1 : gmp_udiv_qr_3by2_safety_wit_1.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_2 : gmp_udiv_qr_3by2_safety_wit_2.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_3 : gmp_udiv_qr_3by2_safety_wit_3.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_4 : gmp_udiv_qr_3by2_safety_wit_4.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_5 : gmp_udiv_qr_3by2_safety_wit_5.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_6 : gmp_udiv_qr_3by2_safety_wit_6.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_7 : gmp_udiv_qr_3by2_safety_wit_7.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_8 : gmp_udiv_qr_3by2_safety_wit_8.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_9 : gmp_udiv_qr_3by2_safety_wit_9.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_10 : gmp_udiv_qr_3by2_safety_wit_10.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_11 : gmp_udiv_qr_3by2_safety_wit_11.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_12 : gmp_udiv_qr_3by2_safety_wit_12.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_13 : gmp_udiv_qr_3by2_safety_wit_13.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_14 : gmp_udiv_qr_3by2_safety_wit_14.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_15 : gmp_udiv_qr_3by2_safety_wit_15.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_16 : gmp_udiv_qr_3by2_safety_wit_16.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_17 : gmp_udiv_qr_3by2_safety_wit_17.
Axiom proof_of_gmp_udiv_qr_3by2_safety_wit_18 : gmp_udiv_qr_3by2_safety_wit_18.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_1 : gmp_udiv_qr_3by2_entail_wit_1.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_2 : gmp_udiv_qr_3by2_entail_wit_2.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_3_1 : gmp_udiv_qr_3by2_entail_wit_3_1.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_3_2 : gmp_udiv_qr_3by2_entail_wit_3_2.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_3_3 : gmp_udiv_qr_3by2_entail_wit_3_3.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_3_4 : gmp_udiv_qr_3by2_entail_wit_3_4.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_4_1 : gmp_udiv_qr_3by2_entail_wit_4_1.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_4_2 : gmp_udiv_qr_3by2_entail_wit_4_2.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_4_3 : gmp_udiv_qr_3by2_entail_wit_4_3.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_4_4 : gmp_udiv_qr_3by2_entail_wit_4_4.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_5_1 : gmp_udiv_qr_3by2_entail_wit_5_1.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_5_2 : gmp_udiv_qr_3by2_entail_wit_5_2.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_5_3 : gmp_udiv_qr_3by2_entail_wit_5_3.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_5_4 : gmp_udiv_qr_3by2_entail_wit_5_4.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_5_5 : gmp_udiv_qr_3by2_entail_wit_5_5.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_5_6 : gmp_udiv_qr_3by2_entail_wit_5_6.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_5_7 : gmp_udiv_qr_3by2_entail_wit_5_7.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_5_8 : gmp_udiv_qr_3by2_entail_wit_5_8.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_6_1 : gmp_udiv_qr_3by2_entail_wit_6_1.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_6_2 : gmp_udiv_qr_3by2_entail_wit_6_2.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_6_3 : gmp_udiv_qr_3by2_entail_wit_6_3.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_7_1 : gmp_udiv_qr_3by2_entail_wit_7_1.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_7_2 : gmp_udiv_qr_3by2_entail_wit_7_2.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_7_3 : gmp_udiv_qr_3by2_entail_wit_7_3.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_7_4 : gmp_udiv_qr_3by2_entail_wit_7_4.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_7_5 : gmp_udiv_qr_3by2_entail_wit_7_5.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_7_6 : gmp_udiv_qr_3by2_entail_wit_7_6.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_1 : gmp_udiv_qr_3by2_entail_wit_8_1.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_2 : gmp_udiv_qr_3by2_entail_wit_8_2.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_3 : gmp_udiv_qr_3by2_entail_wit_8_3.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_4 : gmp_udiv_qr_3by2_entail_wit_8_4.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_5 : gmp_udiv_qr_3by2_entail_wit_8_5.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_6 : gmp_udiv_qr_3by2_entail_wit_8_6.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_7 : gmp_udiv_qr_3by2_entail_wit_8_7.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_8 : gmp_udiv_qr_3by2_entail_wit_8_8.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_9 : gmp_udiv_qr_3by2_entail_wit_8_9.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_10 : gmp_udiv_qr_3by2_entail_wit_8_10.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_11 : gmp_udiv_qr_3by2_entail_wit_8_11.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_8_12 : gmp_udiv_qr_3by2_entail_wit_8_12.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_9_1 : gmp_udiv_qr_3by2_entail_wit_9_1.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_9_2 : gmp_udiv_qr_3by2_entail_wit_9_2.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_9_3 : gmp_udiv_qr_3by2_entail_wit_9_3.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_9_4 : gmp_udiv_qr_3by2_entail_wit_9_4.
Axiom proof_of_gmp_udiv_qr_3by2_entail_wit_9_5 : gmp_udiv_qr_3by2_entail_wit_9_5.
Axiom proof_of_gmp_udiv_qr_3by2_return_wit_1 : gmp_udiv_qr_3by2_return_wit_1.
Axiom proof_of_gmp_udiv_qr_3by2_partial_solve_wit_1 : gmp_udiv_qr_3by2_partial_solve_wit_1.
Axiom proof_of_gmp_udiv_qr_3by2_partial_solve_wit_2 : gmp_udiv_qr_3by2_partial_solve_wit_2.
Axiom proof_of_gmp_udiv_qr_3by2_partial_solve_wit_3 : gmp_udiv_qr_3by2_partial_solve_wit_3.
Axiom proof_of_gmp_udiv_qr_3by2_partial_solve_wit_4 : gmp_udiv_qr_3by2_partial_solve_wit_4.
Axiom proof_of_gmp_udiv_qr_3by2_partial_solve_wit_5 : gmp_udiv_qr_3by2_partial_solve_wit_5.

End VC_Correct.
