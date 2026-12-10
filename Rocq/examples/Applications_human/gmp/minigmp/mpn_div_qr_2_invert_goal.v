From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_div_qr_2_invert.
Definition default : naive_C_Rules.Spec ([ * struct "gmp_div_inverse"; u32; u32], void)%ctype :=
  fun F =>
HoareFun ([ * struct "gmp_div_inverse"; u32; u32], void)%ctype
  (fun '((_ as inv), ((_ as d1), (_ as d0))) =>
  (“ (0 < d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  (div_inverse_slot inv )))
  (fun '((_ as inv), ((_ as d1), (_ as d0))) (_ : unit) =>
  ((store_div_inverse inv 2 ((d1 * UINT_MOD ) + d0 ) )))
  F.
End mpn_div_qr_2_invert.
Module mpn_invert_3by2.
Definition default : naive_C_Rules.Spec ([u32; u32], u32)%ctype :=
  fun F =>
HoareFun ([u32; u32], u32)%ctype
  (fun '((_ as u1), (_ as u0)) =>
  (“ ((UINT_MOD ÷ 2 ) <= u1) ”
  &&  “ (u1 <= UINT_MAX) ”
  &&  “ (0 <= u0) ”
  &&  “ (u0 <= UINT_MAX) ”
  &&  emp))
  (fun '((_ as u1), (_ as u0)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= UINT_MAX) ”
  &&  “ (((retval + UINT_MOD ) * ((UINT_MOD * u1 ) + u0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 )) ”
  &&  “ (((Z.pow (UINT_MOD) (3)) - 1 ) < (((retval + UINT_MOD ) + 1 ) * ((UINT_MOD * u1 ) + u0 ) )) ”
  &&  emp))
  F.
End mpn_invert_3by2.
Module gmp_clz.
Definition default : naive_C_Rules.Spec ([u32], u32)%ctype :=
  fun F =>
HoareFun ([u32], u32)%ctype
  (fun x =>
  (“ (0 < x) ”
  &&  “ (x <= UINT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (x * (Z.pow (2) (retval)) )) ”
  &&  “ ((x * (Z.pow (2) (retval)) ) < (Z.pow (2) (32))) ”
  &&  emp))
  F.
End gmp_clz.
End Specs.

Module FnPtrSpec.
Module mpn_div_qr_2_invert.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_2_invert" ) ) Specs.mpn_div_qr_2_invert.default.
End mpn_div_qr_2_invert.
Module mpn_invert_3by2.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_invert_3by2" ) ) Specs.mpn_invert_3by2.default.
End mpn_invert_3by2.
Module gmp_clz.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_clz" ) ) Specs.gmp_clz.default.
End gmp_clz.
End FnPtrSpec.

(*----- Function mpn_div_qr_2_invert -----*)

Definition mpn_div_qr_2_invert_safety_wit_1 :=
forall (inv: Z) (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (0 < d1)) (PreH2 : (d1 <= UINT_MAX)) (PreH3 : (0 <= d0)) (PreH4 : (d0 <= UINT_MAX)) (PreH5 : (0 <= shift)) (PreH6 : (shift < 32)) (PreH7 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH8 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_2_invert_safety_wit_2 :=
forall (inv: Z) (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ ((32 - shift ) <= 31) ”
  &&  “ (0 <= (32 - shift )) ”
.

Definition mpn_div_qr_2_invert_safety_wit_3 :=
forall (inv: Z) (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ (shift <= 31) ”
  &&  “ (0 <= shift) ”
.

Definition mpn_div_qr_2_invert_safety_wit_4 :=
forall (inv: Z) (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d1" ) )) # UInt  |-> d1)
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition mpn_div_qr_2_invert_safety_wit_5 :=
forall (inv: Z) (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d1" ) )) # UInt  |-> (Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift ))))
  **  ((( &( "d0" ) )) # UInt  |-> d0)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ (shift <= 31) ”
  &&  “ (0 <= shift) ”
.

Definition mpn_div_qr_2_invert_entail_wit_1 :=
(
forall (inv: Z) (d1: Z) (d0: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (retval)) ))) (PreH4 : ((d1 * (Z.pow (2) (retval)) ) < (Z.pow (2) (32)))) (PreH5 : (0 < d1)) (PreH6 : (d1 <= UINT_MAX)) (PreH7 : (0 <= d0)) (PreH8 : (d0 <= UINT_MAX)),
  (div_inverse_slot inv )
|--
  “ (0 < d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (retval)) )) ”
  &&  “ ((d1 * (Z.pow (2) (retval)) ) < (Z.pow (2) (32))) ”
  &&  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
) \/
(
forall (inv: Z) (d1: Z) (d0: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (retval)) ))) (PreH4 : ((d1 * (Z.pow (2) (retval)) ) < (Z.pow (2) (32)))) (PreH5 : (0 < d1)) (PreH6 : (d1 <= UINT_MAX)) (PreH7 : (0 <= d0)) (PreH8 : (d0 <= UINT_MAX)),
  (div_inverse_slot inv )
|--
  EX (x: Z)  (x_2: Z)  (x_3: Z)  (x_4: Z) ,
  “ (0 < d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (retval)) )) ”
  &&  “ ((d1 * (Z.pow (2) (retval)) ) < (Z.pow (2) (32))) ”
  &&  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> x_4)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> x_3)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> x_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> x)
).

Definition mpn_div_qr_2_invert_entail_wit_2_1 :=
(
forall (inv: Z) (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  EX (inv_shift: Z) ,
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) )) ”
  &&  “ ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32))) ”
  &&  “ ((((Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift ))) * UINT_MOD ) + (unsigned_last_nbits ((Z.shiftl d0 shift)) (32)) ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= (Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift )))) ”
  &&  “ ((Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift ))) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((Z.shiftl d0 shift)) (32))) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl d0 shift)) (32)) <= UINT_MAX) ”
  &&  “ (inv_shift = shift) ”
  &&  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> inv_shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
) \/
(
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((Z.shiftl d0 shift)) (32)) <= UINT_MAX) ”
  &&  “ (0 <= (unsigned_last_nbits ((Z.shiftl d0 shift)) (32))) ”
  &&  “ ((Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift ))) <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= (Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift )))) ”
  &&  “ ((((Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift ))) * UINT_MOD ) + (unsigned_last_nbits ((Z.shiftl d0 shift)) (32)) ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) )) ”
  &&  emp
).

Definition mpn_div_qr_2_invert_entail_wit_2_1_split_goal_1 :=
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((unsigned_last_nbits ((Z.shiftl d0 shift)) (32)) <= UINT_MAX)
.

Definition mpn_div_qr_2_invert_entail_wit_2_1_split_goal_2 :=
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  (0 <= (unsigned_last_nbits ((Z.shiftl d0 shift)) (32)))
.

Definition mpn_div_qr_2_invert_entail_wit_2_1_split_goal_3 :=
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift ))) <= UINT_MAX)
.

Definition mpn_div_qr_2_invert_entail_wit_2_1_split_goal_4 :=
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((UINT_MOD ÷ 2 ) <= (Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift ))))
.

Definition mpn_div_qr_2_invert_entail_wit_2_1_split_goal_5 :=
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift > 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((((Z.lor (unsigned_last_nbits ((Z.shiftl d1 shift)) (32)) (Z.shiftr d0 (32 - shift ))) * UINT_MOD ) + (unsigned_last_nbits ((Z.shiftl d0 shift)) (32)) ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) ))
.

Definition mpn_div_qr_2_invert_entail_wit_2_2 :=
(
forall (inv: Z) (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift <= 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  EX (inv_shift: Z) ,
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) )) ”
  &&  “ ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32))) ”
  &&  “ (((d1 * UINT_MOD ) + d0 ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  “ (inv_shift = shift) ”
  &&  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> inv_shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
) \/
(
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift <= 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  TT && emp 
|--
  “ ((UINT_MOD ÷ 2 ) <= d1) ”
  &&  “ (((d1 * UINT_MOD ) + d0 ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) )) ”
  &&  emp
).

Definition mpn_div_qr_2_invert_entail_wit_2_2_split_goal_1 :=
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift <= 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((UINT_MOD ÷ 2 ) <= d1)
.

Definition mpn_div_qr_2_invert_entail_wit_2_2_split_goal_2 :=
forall (d1: Z) (d0: Z) (shift: Z)  (PreH1 : (shift <= 0)) (PreH2 : (0 < d1)) (PreH3 : (d1 <= UINT_MAX)) (PreH4 : (0 <= d0)) (PreH5 : (d0 <= UINT_MAX)) (PreH6 : (0 <= shift)) (PreH7 : (shift < 32)) (PreH8 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH9 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  (((d1 * UINT_MOD ) + d0 ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) ))
.

Definition mpn_div_qr_2_invert_return_wit_1 :=
(
forall (inv: Z) (d1: Z) (d0: Z) (nd1: Z) (nd0: Z) (shift: Z) (inv_shift: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (((retval + UINT_MOD ) * ((UINT_MOD * nd1 ) + nd0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH4 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((retval + UINT_MOD ) + 1 ) * ((UINT_MOD * nd1 ) + nd0 ) ))) (PreH5 : (0 <= shift)) (PreH6 : (shift < 32)) (PreH7 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH8 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))) (PreH9 : (((nd1 * UINT_MOD ) + nd0 ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) ))) (PreH10 : ((UINT_MOD ÷ 2 ) <= nd1)) (PreH11 : (nd1 <= UINT_MAX)) (PreH12 : (0 <= nd0)) (PreH13 : (nd0 <= UINT_MAX)) (PreH14 : (inv_shift = shift)),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> inv_shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> nd1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> nd0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> retval)
|--
  (store_div_inverse inv 2 ((d1 * UINT_MOD ) + d0 ) )
) \/
(
forall (inv: Z) (d1: Z) (d0: Z) (nd1: Z) (nd0: Z) (shift: Z) (inv_shift: Z) (retval: Z)  (PreH1 : (inv_shift <= UINT_MAX)) (PreH2 : (retval >= 0)) (PreH3 : (nd0 >= 0)) (PreH4 : (nd1 >= 0)) (PreH5 : (inv_shift >= 0)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= UINT_MAX)) (PreH8 : (((retval + UINT_MOD ) * ((UINT_MOD * nd1 ) + nd0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH9 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((retval + UINT_MOD ) + 1 ) * ((UINT_MOD * nd1 ) + nd0 ) ))) (PreH10 : (0 <= shift)) (PreH11 : (shift < 32)) (PreH12 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH13 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))) (PreH14 : (((nd1 * UINT_MOD ) + nd0 ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) ))) (PreH15 : ((UINT_MOD ÷ 2 ) <= nd1)) (PreH16 : (nd1 <= UINT_MAX)) (PreH17 : (0 <= nd0)) (PreH18 : (nd0 <= UINT_MAX)) (PreH19 : (inv_shift = shift)),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> inv_shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> nd1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> nd0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> retval)
|--
  (store_div_inverse inv 2 ((d1 * UINT_MOD ) + d0 ) )
).

Definition mpn_div_qr_2_invert_return_wit_1_split_goal_spatial :=
forall (inv: Z) (d1: Z) (d0: Z) (nd1: Z) (nd0: Z) (shift: Z) (inv_shift: Z) (retval: Z)  (PreH1 : (inv_shift <= UINT_MAX)) (PreH2 : (retval >= 0)) (PreH3 : (nd0 >= 0)) (PreH4 : (nd1 >= 0)) (PreH5 : (inv_shift >= 0)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= UINT_MAX)) (PreH8 : (((retval + UINT_MOD ) * ((UINT_MOD * nd1 ) + nd0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH9 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((retval + UINT_MOD ) + 1 ) * ((UINT_MOD * nd1 ) + nd0 ) ))) (PreH10 : (0 <= shift)) (PreH11 : (shift < 32)) (PreH12 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH13 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))) (PreH14 : (((nd1 * UINT_MOD ) + nd0 ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) ))) (PreH15 : ((UINT_MOD ÷ 2 ) <= nd1)) (PreH16 : (nd1 <= UINT_MAX)) (PreH17 : (0 <= nd0)) (PreH18 : (nd0 <= UINT_MAX)) (PreH19 : (inv_shift = shift)),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> inv_shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> nd1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> nd0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> retval)
|--
  (store_div_inverse inv 2 ((d1 * UINT_MOD ) + d0 ) )
.

Definition mpn_div_qr_2_invert_partial_solve_wit_1 :=
forall (inv: Z) (d1: Z) (d0: Z)  (PreH1 : (0 < d1)) (PreH2 : (d1 <= UINT_MAX)) (PreH3 : (0 <= d0)) (PreH4 : (d0 <= UINT_MAX)),
  (div_inverse_slot inv )
|--
  “ (0 < d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 < d1) ”
  &&  “ (d1 <= UINT_MAX) ”
  &&  “ (0 <= d0) ”
  &&  “ (d0 <= UINT_MAX) ”
  &&  (div_inverse_slot inv )
.

Definition mpn_div_qr_2_invert_partial_solve_wit_2 :=
forall (inv: Z) (d1: Z) (d0: Z) (nd1: Z) (nd0: Z) (shift: Z) (inv_shift: Z)  (PreH1 : (0 <= shift)) (PreH2 : (shift < 32)) (PreH3 : ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) ))) (PreH4 : ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))) (PreH5 : (((nd1 * UINT_MOD ) + nd0 ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) ))) (PreH6 : ((UINT_MOD ÷ 2 ) <= nd1)) (PreH7 : (nd1 <= UINT_MAX)) (PreH8 : (0 <= nd0)) (PreH9 : (nd0 <= UINT_MAX)) (PreH10 : (inv_shift = shift)),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> inv_shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> nd1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> nd0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ ((UINT_MOD ÷ 2 ) <= nd1) ”
  &&  “ (nd1 <= UINT_MAX) ”
  &&  “ (0 <= nd0) ”
  &&  “ (nd0 <= UINT_MAX) ”
  &&  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (d1 * (Z.pow (2) (shift)) )) ”
  &&  “ ((d1 * (Z.pow (2) (shift)) ) < (Z.pow (2) (32))) ”
  &&  “ (((nd1 * UINT_MOD ) + nd0 ) = (((d1 * UINT_MOD ) + d0 ) * (Z.pow (2) (shift)) )) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= nd1) ”
  &&  “ (nd1 <= UINT_MAX) ”
  &&  “ (0 <= nd0) ”
  &&  “ (nd0 <= UINT_MAX) ”
  &&  “ (inv_shift = shift) ”
  &&  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> inv_shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> nd1)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> nd0)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_div_qr_2_invert_safety_wit_1 : mpn_div_qr_2_invert_safety_wit_1.
Axiom proof_of_mpn_div_qr_2_invert_safety_wit_2 : mpn_div_qr_2_invert_safety_wit_2.
Axiom proof_of_mpn_div_qr_2_invert_safety_wit_3 : mpn_div_qr_2_invert_safety_wit_3.
Axiom proof_of_mpn_div_qr_2_invert_safety_wit_4 : mpn_div_qr_2_invert_safety_wit_4.
Axiom proof_of_mpn_div_qr_2_invert_safety_wit_5 : mpn_div_qr_2_invert_safety_wit_5.
Axiom proof_of_mpn_div_qr_2_invert_entail_wit_1 : mpn_div_qr_2_invert_entail_wit_1.
Axiom proof_of_mpn_div_qr_2_invert_entail_wit_2_1 : mpn_div_qr_2_invert_entail_wit_2_1.
Axiom proof_of_mpn_div_qr_2_invert_entail_wit_2_2 : mpn_div_qr_2_invert_entail_wit_2_2.
Axiom proof_of_mpn_div_qr_2_invert_return_wit_1 : mpn_div_qr_2_invert_return_wit_1.
Axiom proof_of_mpn_div_qr_2_invert_partial_solve_wit_1 : mpn_div_qr_2_invert_partial_solve_wit_1.
Axiom proof_of_mpn_div_qr_2_invert_partial_solve_wit_2 : mpn_div_qr_2_invert_partial_solve_wit_2.

End VC_Correct.
