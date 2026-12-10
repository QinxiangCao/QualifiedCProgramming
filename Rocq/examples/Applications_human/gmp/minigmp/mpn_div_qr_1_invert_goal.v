From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_div_qr_1_invert.
Definition default : naive_C_Rules.Spec ([ * struct "gmp_div_inverse"; u32], void)%ctype :=
  fun F =>
HoareFun ([ * struct "gmp_div_inverse"; u32], void)%ctype
  (fun '((_ as inv), (_ as d)) =>
  (“ (0 < d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  (div_inverse_slot inv )))
  (fun '((_ as inv), (_ as d)) (_ : unit) =>
  ((store_div_inverse inv 1 d )))
  F.
End mpn_div_qr_1_invert.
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
Module mpn_div_qr_1_invert.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_div_qr_1_invert" ) ) Specs.mpn_div_qr_1_invert.default.
End mpn_div_qr_1_invert.
Module mpn_invert_3by2.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_invert_3by2" ) ) Specs.mpn_invert_3by2.default.
End mpn_invert_3by2.
Module gmp_clz.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_clz" ) ) Specs.gmp_clz.default.
End gmp_clz.
End FnPtrSpec.

(*----- Function mpn_div_qr_1_invert -----*)

Definition mpn_div_qr_1_invert_safety_wit_1 :=
forall (inv: Z) (d: Z) (shift: Z)  (PreH1 : (0 < d)) (PreH2 : (d <= UINT_MAX)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH6 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ (shift <= 31) ”
  &&  “ (0 <= shift) ”
.

Definition mpn_div_qr_1_invert_safety_wit_2 :=
forall (inv: Z) (d: Z) (shift: Z)  (PreH1 : (0 < d)) (PreH2 : (d <= UINT_MAX)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH6 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_div_qr_1_invert_entail_wit_1 :=
(
forall (inv: Z) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (retval)) ))) (PreH4 : ((d * (Z.pow (2) (retval)) ) < (Z.pow (2) (32)))) (PreH5 : (0 < d)) (PreH6 : (d <= UINT_MAX)),
  (div_inverse_slot inv )
|--
  “ (0 < d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (d * (Z.pow (2) (retval)) )) ”
  &&  “ ((d * (Z.pow (2) (retval)) ) < (Z.pow (2) (32))) ”
  &&  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
) \/
(
forall (inv: Z) (d: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (retval)) ))) (PreH4 : ((d * (Z.pow (2) (retval)) ) < (Z.pow (2) (32)))) (PreH5 : (0 < d)) (PreH6 : (d <= UINT_MAX)),
  (div_inverse_slot inv )
|--
  EX (x: Z)  (x_2: Z)  (x_3: Z)  (x_4: Z) ,
  “ (0 < d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (d * (Z.pow (2) (retval)) )) ”
  &&  “ ((d * (Z.pow (2) (retval)) ) < (Z.pow (2) (32))) ”
  &&  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> x_4)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |-> x_3)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> x_2)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> x)
).

Definition mpn_div_qr_1_invert_return_wit_1 :=
(
forall (inv: Z) (d: Z) (shift: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= UINT_MAX)) (PreH3 : (((retval + UINT_MOD ) * ((UINT_MOD * (unsigned_last_nbits ((Z.shiftl d shift)) (32)) ) + 0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH4 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((retval + UINT_MOD ) + 1 ) * ((UINT_MOD * (unsigned_last_nbits ((Z.shiftl d shift)) (32)) ) + 0 ) ))) (PreH5 : (0 < d)) (PreH6 : (d <= UINT_MAX)) (PreH7 : (0 <= shift)) (PreH8 : (shift < 32)) (PreH9 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH10 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> retval)
|--
  (store_div_inverse inv 1 d )
) \/
(
forall (inv: Z) (d: Z) (shift: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) <= UINT_MAX)) (PreH2 : (shift <= UINT_MAX)) (PreH3 : (retval >= 0)) (PreH4 : ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) >= 0)) (PreH5 : (shift >= 0)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= UINT_MAX)) (PreH8 : (((retval + UINT_MOD ) * ((UINT_MOD * (unsigned_last_nbits ((Z.shiftl d shift)) (32)) ) + 0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH9 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((retval + UINT_MOD ) + 1 ) * ((UINT_MOD * (unsigned_last_nbits ((Z.shiftl d shift)) (32)) ) + 0 ) ))) (PreH10 : (0 < d)) (PreH11 : (d <= UINT_MAX)) (PreH12 : (0 <= shift)) (PreH13 : (shift < 32)) (PreH14 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH15 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> retval)
|--
  (store_div_inverse inv 1 d )
).

Definition mpn_div_qr_1_invert_return_wit_1_split_goal_spatial :=
forall (inv: Z) (d: Z) (shift: Z) (retval: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) <= UINT_MAX)) (PreH2 : (shift <= UINT_MAX)) (PreH3 : (retval >= 0)) (PreH4 : ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) >= 0)) (PreH5 : (shift >= 0)) (PreH6 : (0 <= retval)) (PreH7 : (retval <= UINT_MAX)) (PreH8 : (((retval + UINT_MOD ) * ((UINT_MOD * (unsigned_last_nbits ((Z.shiftl d shift)) (32)) ) + 0 ) ) <= ((Z.pow (UINT_MOD) (3)) - 1 ))) (PreH9 : (((Z.pow (UINT_MOD) (3)) - 1 ) < (((retval + UINT_MOD ) + 1 ) * ((UINT_MOD * (unsigned_last_nbits ((Z.shiftl d shift)) (32)) ) + 0 ) ))) (PreH10 : (0 < d)) (PreH11 : (d <= UINT_MAX)) (PreH12 : (0 <= shift)) (PreH13 : (shift < 32)) (PreH14 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH15 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |-> retval)
|--
  (store_div_inverse inv 1 d )
.

Definition mpn_div_qr_1_invert_partial_solve_wit_1 :=
forall (inv: Z) (d: Z)  (PreH1 : (0 < d)) (PreH2 : (d <= UINT_MAX)),
  (div_inverse_slot inv )
|--
  “ (0 < d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 < d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  (div_inverse_slot inv )
.

Definition mpn_div_qr_1_invert_partial_solve_wit_2_pure :=
(
forall (inv: Z) (d: Z) (shift: Z)  (PreH1 : (0 < d)) (PreH2 : (d <= UINT_MAX)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH6 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) <= UINT_MAX) ”
  &&  “ ((UINT_MOD ÷ 2 ) <= (unsigned_last_nbits ((Z.shiftl d shift)) (32))) ”
) \/
(
forall (inv: Z) (d: Z) (shift: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) <= UINT_MAX)) (PreH2 : (shift <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) >= 0)) (PreH4 : (shift >= 0)) (PreH5 : (d >= 0)) (PreH6 : (0 < d)) (PreH7 : (d <= UINT_MAX)) (PreH8 : (0 <= shift)) (PreH9 : (shift < 32)) (PreH10 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH11 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ ((UINT_MOD ÷ 2 ) <= (unsigned_last_nbits ((Z.shiftl d shift)) (32))) ”
).

Definition mpn_div_qr_1_invert_partial_solve_wit_2_pure_split_goal_1 :=
forall (inv: Z) (d: Z) (shift: Z)  (PreH1 : ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) <= UINT_MAX)) (PreH2 : (shift <= UINT_MAX)) (PreH3 : ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) >= 0)) (PreH4 : (shift >= 0)) (PreH5 : (d >= 0)) (PreH6 : (0 < d)) (PreH7 : (d <= UINT_MAX)) (PreH8 : (0 <= shift)) (PreH9 : (shift < 32)) (PreH10 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH11 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((( &( "inv" ) )) # Ptr  |-> inv)
  **  ((( &( "d" ) )) # UInt  |-> d)
  **  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ ((UINT_MOD ÷ 2 ) <= (unsigned_last_nbits ((Z.shiftl d shift)) (32))) ”
.

Definition mpn_div_qr_1_invert_partial_solve_wit_2_aux :=
forall (inv: Z) (d: Z) (shift: Z)  (PreH1 : (0 < d)) (PreH2 : (d <= UINT_MAX)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) ))) (PreH6 : ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32)))),
  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
|--
  “ ((UINT_MOD ÷ 2 ) <= (unsigned_last_nbits ((Z.shiftl d shift)) (32))) ”
  &&  “ ((unsigned_last_nbits ((Z.shiftl d shift)) (32)) <= UINT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= UINT_MAX) ”
  &&  “ (0 < d) ”
  &&  “ (d <= UINT_MAX) ”
  &&  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ ((Z.pow (2) (31)) <= (d * (Z.pow (2) (shift)) )) ”
  &&  “ ((d * (Z.pow (2) (shift)) ) < (Z.pow (2) (32))) ”
  &&  ((&((inv)  # "gmp_div_inverse" ->ₛ "shift")) # UInt  |-> shift)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d1")) # UInt  |-> (unsigned_last_nbits ((Z.shiftl d shift)) (32)))
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "d0")) # UInt  |->_)
  **  ((&((inv)  # "gmp_div_inverse" ->ₛ "di")) # UInt  |->_)
.

Definition mpn_div_qr_1_invert_partial_solve_wit_2 := mpn_div_qr_1_invert_partial_solve_wit_2_pure -> mpn_div_qr_1_invert_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpn_div_qr_1_invert_safety_wit_1 : mpn_div_qr_1_invert_safety_wit_1.
Axiom proof_of_mpn_div_qr_1_invert_safety_wit_2 : mpn_div_qr_1_invert_safety_wit_2.
Axiom proof_of_mpn_div_qr_1_invert_entail_wit_1 : mpn_div_qr_1_invert_entail_wit_1.
Axiom proof_of_mpn_div_qr_1_invert_return_wit_1 : mpn_div_qr_1_invert_return_wit_1.
Axiom proof_of_mpn_div_qr_1_invert_partial_solve_wit_1 : mpn_div_qr_1_invert_partial_solve_wit_1.
Axiom proof_of_mpn_div_qr_1_invert_partial_solve_wit_2_pure : mpn_div_qr_1_invert_partial_solve_wit_2_pure.
Axiom proof_of_mpn_div_qr_1_invert_partial_solve_wit_2 : mpn_div_qr_1_invert_partial_solve_wit_2.

End VC_Correct.
