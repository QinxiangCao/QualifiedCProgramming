From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module gmp_udiv_qrnnd_preinv.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; u32; u32; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * u32;  * u32; u32; u32; u32; u32], void)%ctype
  (fun '((_ as q), ((_ as r), ((_ as nh), ((_ as nl), ((_ as d), (_ as di)))))) =>
  (“ (0 <= nh) ”
  &&  “ (nh < d) ”
  &&  “ (0 <= nl) ”
  &&  “ (nl <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 <= di) ”
  &&  “ (di <= UINT_MAX) ”
  &&  “ (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)))
  (fun '((_ as q), ((_ as r), ((_ as nh), ((_ as nl), ((_ as d), (_ as di)))))) (_ : unit) =>
  (EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)))
  F.
End gmp_udiv_qrnnd_preinv.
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
Module gmp_udiv_qrnnd_preinv.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_udiv_qrnnd_preinv" ) ) Specs.gmp_udiv_qrnnd_preinv.default.
End gmp_udiv_qrnnd_preinv.
Module gmp_umul_ppmm.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_umul_ppmm" ) ) Specs.gmp_umul_ppmm.default.
End gmp_umul_ppmm.
End FnPtrSpec.

(*----- Function gmp_udiv_qrnnd_preinv -----*)

Definition gmp_udiv_qrnnd_preinv_safety_wit_1 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w1_value)) (PreH2 : (w1_value <= UINT_MAX)) (PreH3 : (w0_value >= 0)) (PreH4 : (0 <= w0_value)) (PreH5 : (w0_value <= UINT_MAX)) (PreH6 : (nh <= UINT_MAX)) (PreH7 : (w1_value <= UINT_MAX)) (PreH8 : (di >= 0)) (PreH9 : (d >= 0)) (PreH10 : (nl >= 0)) (PreH11 : (nh >= 0)) (PreH12 : (w1_value >= 0)) (PreH13 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH14 : (0 <= nh)) (PreH15 : (nh < d)) (PreH16 : (0 <= nl)) (PreH17 : (nl <= UINT_MAX)) (PreH18 : ((UINT_MOD ÷ 2 ) <= d)) (PreH19 : (d <= UINT_MAX)) (PreH20 : (0 <= di)) (PreH21 : (di <= UINT_MAX)) (PreH22 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH23 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> w1_value)
  **  ((( &( "ql" ) )) # UInt  |-> w0_value)
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qrnnd_preinv_safety_wit_2 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH2 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH3 : (0 <= w1_value)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (w0_value >= 0)) (PreH6 : (0 <= w0_value)) (PreH7 : (w0_value <= UINT_MAX)) (PreH8 : (nh <= UINT_MAX)) (PreH9 : (w1_value <= UINT_MAX)) (PreH10 : (di >= 0)) (PreH11 : (d >= 0)) (PreH12 : (nl >= 0)) (PreH13 : (nh >= 0)) (PreH14 : (w1_value >= 0)) (PreH15 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH16 : (0 <= nh)) (PreH17 : (nh < d)) (PreH18 : (0 <= nl)) (PreH19 : (nl <= UINT_MAX)) (PreH20 : ((UINT_MOD ÷ 2 ) <= d)) (PreH21 : (d <= UINT_MAX)) (PreH22 : (0 <= di)) (PreH23 : (di <= UINT_MAX)) (PreH24 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH25 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)))
  **  ((( &( "ql" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |-> (unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)))
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition gmp_udiv_qrnnd_preinv_safety_wit_3 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH2 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH3 : (0 <= w1_value)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (w0_value >= 0)) (PreH6 : (0 <= w0_value)) (PreH7 : (w0_value <= UINT_MAX)) (PreH8 : (nh <= UINT_MAX)) (PreH9 : (w1_value <= UINT_MAX)) (PreH10 : (di >= 0)) (PreH11 : (d >= 0)) (PreH12 : (nl >= 0)) (PreH13 : (nh >= 0)) (PreH14 : (w1_value >= 0)) (PreH15 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH16 : (0 <= nh)) (PreH17 : (nh < d)) (PreH18 : (0 <= nl)) (PreH19 : (nl <= UINT_MAX)) (PreH20 : ((UINT_MOD ÷ 2 ) <= d)) (PreH21 : (d <= UINT_MAX)) (PreH22 : (0 <= di)) (PreH23 : (di <= UINT_MAX)) (PreH24 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH25 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)))
  **  ((( &( "ql" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |-> (unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)))
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (0 <> (INT_MIN)) ”
.

Definition gmp_udiv_qrnnd_preinv_safety_wit_4 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH2 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH3 : (0 <= w1_value)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (w0_value >= 0)) (PreH6 : (0 <= w0_value)) (PreH7 : (w0_value <= UINT_MAX)) (PreH8 : (nh <= UINT_MAX)) (PreH9 : (w1_value <= UINT_MAX)) (PreH10 : (di >= 0)) (PreH11 : (d >= 0)) (PreH12 : (nl >= 0)) (PreH13 : (nh >= 0)) (PreH14 : (w1_value >= 0)) (PreH15 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH16 : (0 <= nh)) (PreH17 : (nh < d)) (PreH18 : (0 <= nl)) (PreH19 : (nl <= UINT_MAX)) (PreH20 : ((UINT_MOD ÷ 2 ) <= d)) (PreH21 : (d <= UINT_MAX)) (PreH22 : (0 <= di)) (PreH23 : (di <= UINT_MAX)) (PreH24 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH25 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)))
  **  ((( &( "ql" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |-> (unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)))
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition gmp_udiv_qrnnd_preinv_safety_wit_5 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH2 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH3 : (0 <= w1_value)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (w0_value >= 0)) (PreH6 : (0 <= w0_value)) (PreH7 : (w0_value <= UINT_MAX)) (PreH8 : (nh <= UINT_MAX)) (PreH9 : (w1_value <= UINT_MAX)) (PreH10 : (di >= 0)) (PreH11 : (d >= 0)) (PreH12 : (nl >= 0)) (PreH13 : (nh >= 0)) (PreH14 : (w1_value >= 0)) (PreH15 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH16 : (0 <= nh)) (PreH17 : (nh < d)) (PreH18 : (0 <= nl)) (PreH19 : (nl <= UINT_MAX)) (PreH20 : ((UINT_MOD ÷ 2 ) <= d)) (PreH21 : (d <= UINT_MAX)) (PreH22 : (0 <= di)) (PreH23 : (di <= UINT_MAX)) (PreH24 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH25 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)))
  **  ((( &( "ql" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |-> (unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)))
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (0 <> (INT_MIN)) ”
.

Definition gmp_udiv_qrnnd_preinv_safety_wit_6 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ))
  **  ((( &( "ql" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |-> (-0))
  **  ((( &( "rr" ) )) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ))
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qrnnd_preinv_safety_wit_7 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)))
  **  ((( &( "ql" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |-> (unsigned_last_nbits ((-1)) (32)))
  **  ((( &( "rr" ) )) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ))
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qrnnd_preinv_safety_wit_8 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ))
  **  ((( &( "ql" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |-> (-0))
  **  ((( &( "rr" ) )) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ))
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qrnnd_preinv_safety_wit_9 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "qh" ) )) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)))
  **  ((( &( "ql" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "x" ) )) # UInt  |-> (unsigned_last_nbits ((w0_value + nl )) (32)))
  **  ((( &( "mask" ) )) # UInt  |-> (unsigned_last_nbits ((-1)) (32)))
  **  ((( &( "rr" ) )) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ))
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition gmp_udiv_qrnnd_preinv_entail_wit_1 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH2 : (0 <= nh)) (PreH3 : (nh < d)) (PreH4 : (0 <= nl)) (PreH5 : (nl <= UINT_MAX)) (PreH6 : ((UINT_MOD ÷ 2 ) <= d)) (PreH7 : (d <= UINT_MAX)) (PreH8 : (0 <= di)) (PreH9 : (di <= UINT_MAX)) (PreH10 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH11 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "ql" ) )) # UInt  |-> w0_value)
  **  ((( &( "qh" ) )) # UInt  |-> w1_value)
  **  ((( &( "x" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (nh <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (di >= 0) ”
  &&  “ (d >= 0) ”
  &&  “ (nl >= 0) ”
  &&  “ (nh >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (nh * di )) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh < d) ”
  &&  “ (0 <= nl) ”
  &&  “ (nl <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 <= di) ”
  &&  “ (di <= UINT_MAX) ”
  &&  “ (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) )) ”
  &&  ((( &( "ql" ) )) # UInt  |-> w0_value)
  **  ((( &( "qh" ) )) # UInt  |-> w1_value)
  **  ((( &( "x" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
.

Definition gmp_udiv_qrnnd_preinv_entail_wit_2 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : (0 <= w0_value)) (PreH2 : (w0_value <= UINT_MAX)) (PreH3 : (nh <= UINT_MAX)) (PreH4 : (w1_value <= UINT_MAX)) (PreH5 : (di >= 0)) (PreH6 : (d >= 0)) (PreH7 : (nl >= 0)) (PreH8 : (nh >= 0)) (PreH9 : (w1_value >= 0)) (PreH10 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH11 : (0 <= nh)) (PreH12 : (nh < d)) (PreH13 : (0 <= nl)) (PreH14 : (nl <= UINT_MAX)) (PreH15 : ((UINT_MOD ÷ 2 ) <= d)) (PreH16 : (d <= UINT_MAX)) (PreH17 : (0 <= di)) (PreH18 : (di <= UINT_MAX)) (PreH19 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH20 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((( &( "ql" ) )) # UInt  |-> w0_value)
  **  ((( &( "qh" ) )) # UInt  |-> w1_value)
  **  ((( &( "x" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (0 <= w1_value) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (w0_value >= 0) ”
  &&  “ (0 <= w0_value) ”
  &&  “ (w0_value <= UINT_MAX) ”
  &&  “ (nh <= UINT_MAX) ”
  &&  “ (w1_value <= UINT_MAX) ”
  &&  “ (di >= 0) ”
  &&  “ (d >= 0) ”
  &&  “ (nl >= 0) ”
  &&  “ (nh >= 0) ”
  &&  “ (w1_value >= 0) ”
  &&  “ (((w1_value * UINT_MOD ) + w0_value ) = (nh * di )) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh < d) ”
  &&  “ (0 <= nl) ”
  &&  “ (nl <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 <= di) ”
  &&  “ (di <= UINT_MAX) ”
  &&  “ (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) )) ”
  &&  ((( &( "qh" ) )) # UInt  |-> w1_value)
  **  ((( &( "ql" ) )) # UInt  |-> w0_value)
  **  ((( &( "x" ) )) # UInt  |->_)
  **  ((( &( "mask" ) )) # UInt  |->_)
  **  ((( &( "rr" ) )) # UInt  |->_)
  **  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "nh" ) )) # UInt  |-> nh)
  **  ((( &( "nl" ) )) # UInt  |-> nl)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "di" ) )) # UInt  |-> di)
  **  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_1 :=
(
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |-> (unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) + 1 )) (32)))
  **  ((r) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ))
|--
  EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)
) \/
(
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  TT && emp 
|--
  “ (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) + 1 )) (32)) * d ) + ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ) )) ”
  &&  “ (((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ) < d) ”
  &&  “ ((unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_1 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) + 1 )) (32)) * d ) + ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_2 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ) < d)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_3 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_4 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) + 1 )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_2 :=
(
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)))
  **  ((r) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ))
|--
  EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)
) \/
(
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  TT && emp 
|--
  “ (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)) * d ) + ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ) )) ”
  &&  “ (((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ) < d) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_1 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)) * d ) + ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_2 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ) < d)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_3 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_4 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_3 :=
(
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |-> (unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) + 1 )) (32)))
  **  ((r) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ))
|--
  EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)
) \/
(
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  TT && emp 
|--
  “ (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) + 1 )) (32)) * d ) + ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ) )) ”
  &&  “ (((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ) < d) ”
  &&  “ ((unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_1 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) + 1 )) (32)) * d ) + ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_2 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) - d ) < d)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_3 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_4 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) + 1 )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_4 :=
(
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)))
  **  ((r) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ))
|--
  EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)
) \/
(
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  TT && emp 
|--
  “ (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)) * d ) + ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ) )) ”
  &&  “ (((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ) < d) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_1 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)) * d ) + ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_2 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) - d ) < d)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_3 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_4 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) >= d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) + 1 )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_5 :=
(
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ))
  **  ((r) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)))
|--
  EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)
) \/
(
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  TT && emp 
|--
  “ (((nh * UINT_MOD ) + nl ) = ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) * d ) + (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) )) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32))) ”
  &&  “ (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) <= UINT_MAX) ”
  &&  “ (0 <= ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) )) ”
  &&  emp
).

Definition gmp_udiv_qrnnd_preinv_return_wit_5_split_goal_1 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((nh * UINT_MOD ) + nl ) = ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) * d ) + (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_5_split_goal_2 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_5_split_goal_3 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ) <= UINT_MAX)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_5_split_goal_4 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (-0) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_6 :=
(
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)))
  **  ((r) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)))
|--
  EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)
) \/
(
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  TT && emp 
|--
  “ (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) * d ) + (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) )) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qrnnd_preinv_return_wit_6_split_goal_1 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) * d ) + (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_6_split_goal_2 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_6_split_goal_3 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_6_split_goal_4 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) >= w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 0 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_7 :=
(
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |-> ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ))
  **  ((r) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)))
|--
  EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)
) \/
(
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  TT && emp 
|--
  “ (((nh * UINT_MOD ) + nl ) = ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) * d ) + (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) )) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32))) ”
  &&  “ (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) <= UINT_MAX) ”
  &&  “ (0 <= ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) )) ”
  &&  emp
).

Definition gmp_udiv_qrnnd_preinv_return_wit_7_split_goal_1 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((nh * UINT_MOD ) + nl ) = ((((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) * d ) + (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_7_split_goal_2 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_7_split_goal_3 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ) <= UINT_MAX)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_7_split_goal_4 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-0) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) <= (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= ((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (-0) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_8 :=
(
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)))
  **  ((r) # UInt  |-> (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)))
|--
  EX (qv: Z)  (rv: Z) ,
  “ (0 <= qv) ”
  &&  “ (qv <= UINT_MAX) ”
  &&  “ (0 <= rv) ”
  &&  “ (rv < d) ”
  &&  “ (((nh * UINT_MOD ) + nl ) = ((qv * d ) + rv )) ”
  &&  ((q) # UInt  |-> qv)
  **  ((r) # UInt  |-> rv)
) \/
(
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  TT && emp 
|--
  “ (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) * d ) + (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) )) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32))) ”
  &&  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32))) ”
  &&  emp
).

Definition gmp_udiv_qrnnd_preinv_return_wit_8_split_goal_1 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (((nh * UINT_MOD ) + nl ) = (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) * d ) + (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) ))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_8_split_goal_2 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_return_wit_8_split_goal_3 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)) <= UINT_MAX)
.

Definition gmp_udiv_qrnnd_preinv_return_wit_8_split_goal_4 :=
forall (nh: Z) (nl: Z) (d: Z) (di: Z) (w0_value: Z) (w1_value: Z)  (PreH1 : ((unsigned_last_nbits (((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) + (Z.land (-1) d) )) (32)) < d)) (PreH2 : ((unsigned_last_nbits ((nl - (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) * d )) (32)) )) (32)) > (unsigned_last_nbits ((w0_value + nl )) (32)))) (PreH3 : ((unsigned_last_nbits ((w0_value + nl )) (32)) < w0_value)) (PreH4 : (0 <= w1_value)) (PreH5 : (w1_value <= UINT_MAX)) (PreH6 : (w0_value >= 0)) (PreH7 : (0 <= w0_value)) (PreH8 : (w0_value <= UINT_MAX)) (PreH9 : (nh <= UINT_MAX)) (PreH10 : (w1_value <= UINT_MAX)) (PreH11 : (di >= 0)) (PreH12 : (d >= 0)) (PreH13 : (nl >= 0)) (PreH14 : (nh >= 0)) (PreH15 : (w1_value >= 0)) (PreH16 : (((w1_value * UINT_MOD ) + w0_value ) = (nh * di ))) (PreH17 : (0 <= nh)) (PreH18 : (nh < d)) (PreH19 : (0 <= nl)) (PreH20 : (nl <= UINT_MAX)) (PreH21 : ((UINT_MOD ÷ 2 ) <= d)) (PreH22 : (d <= UINT_MAX)) (PreH23 : (0 <= di)) (PreH24 : (di <= UINT_MAX)) (PreH25 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH26 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  (0 <= (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits ((w1_value + (nh + 1 ) )) (32)) + 1 )) (32)) + (unsigned_last_nbits ((-1)) (32)) )) (32)))
.

Definition gmp_udiv_qrnnd_preinv_partial_solve_wit_1 :=
forall (q: Z) (r: Z) (nh: Z) (nl: Z) (d: Z) (di: Z)  (PreH1 : (0 <= nh)) (PreH2 : (nh < d)) (PreH3 : (0 <= nl)) (PreH4 : (nl <= UINT_MAX)) (PreH5 : ((UINT_MOD ÷ 2 ) <= d)) (PreH6 : (d <= UINT_MAX)) (PreH7 : (0 <= di)) (PreH8 : (di <= UINT_MAX)) (PreH9 : (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH10 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) ))),
  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
|--
  “ (0 <= nh) ”
  &&  “ (nh < d) ”
  &&  “ (0 <= nl) ”
  &&  “ (nl <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 <= di) ”
  &&  “ (di <= UINT_MAX) ”
  &&  “ (((di + UINT_MOD ) * (UINT_MOD * d ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((di + UINT_MOD ) + 1 ) * (UINT_MOD * d ) )) ”
  &&  ((q) # UInt  |->_)
  **  ((r) # UInt  |->_)
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_1 : gmp_udiv_qrnnd_preinv_safety_wit_1.
Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_2 : gmp_udiv_qrnnd_preinv_safety_wit_2.
Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_3 : gmp_udiv_qrnnd_preinv_safety_wit_3.
Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_4 : gmp_udiv_qrnnd_preinv_safety_wit_4.
Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_5 : gmp_udiv_qrnnd_preinv_safety_wit_5.
Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_6 : gmp_udiv_qrnnd_preinv_safety_wit_6.
Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_7 : gmp_udiv_qrnnd_preinv_safety_wit_7.
Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_8 : gmp_udiv_qrnnd_preinv_safety_wit_8.
Axiom proof_of_gmp_udiv_qrnnd_preinv_safety_wit_9 : gmp_udiv_qrnnd_preinv_safety_wit_9.
Axiom proof_of_gmp_udiv_qrnnd_preinv_entail_wit_1 : gmp_udiv_qrnnd_preinv_entail_wit_1.
Axiom proof_of_gmp_udiv_qrnnd_preinv_entail_wit_2 : gmp_udiv_qrnnd_preinv_entail_wit_2.
Axiom proof_of_gmp_udiv_qrnnd_preinv_return_wit_1 : gmp_udiv_qrnnd_preinv_return_wit_1.
Axiom proof_of_gmp_udiv_qrnnd_preinv_return_wit_2 : gmp_udiv_qrnnd_preinv_return_wit_2.
Axiom proof_of_gmp_udiv_qrnnd_preinv_return_wit_3 : gmp_udiv_qrnnd_preinv_return_wit_3.
Axiom proof_of_gmp_udiv_qrnnd_preinv_return_wit_4 : gmp_udiv_qrnnd_preinv_return_wit_4.
Axiom proof_of_gmp_udiv_qrnnd_preinv_return_wit_5 : gmp_udiv_qrnnd_preinv_return_wit_5.
Axiom proof_of_gmp_udiv_qrnnd_preinv_return_wit_6 : gmp_udiv_qrnnd_preinv_return_wit_6.
Axiom proof_of_gmp_udiv_qrnnd_preinv_return_wit_7 : gmp_udiv_qrnnd_preinv_return_wit_7.
Axiom proof_of_gmp_udiv_qrnnd_preinv_return_wit_8 : gmp_udiv_qrnnd_preinv_return_wit_8.
Axiom proof_of_gmp_udiv_qrnnd_preinv_partial_solve_wit_1 : gmp_udiv_qrnnd_preinv_partial_solve_wit_1.

End VC_Correct.
