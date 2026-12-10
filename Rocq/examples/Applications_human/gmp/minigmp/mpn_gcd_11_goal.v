From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpn_gcd_11.
Definition default : naive_C_Rules.Spec ([u32; u32], u32)%ctype :=
  fun F =>
HoareFun ([u32; u32], u32)%ctype
  (fun '((_ as u), (_ as v)) =>
  (“ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ ((u + v ) > 0) ”
  &&  emp))
  (fun '((_ as u), (_ as v)) retval =>
  (“ (retval = (Zgcd (u) (v))) ”
  &&  emp))
  F.
End mpn_gcd_11.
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
Module mpn_gcd_11.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpn_gcd_11" ) ) Specs.mpn_gcd_11.default.
End mpn_gcd_11.
Module gmp_ctz.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_ctz" ) ) Specs.gmp_ctz.default.
End gmp_ctz.
Module gmp_clz.
Definition default : Assertion :=
  func_ptr_spec ( &( "gmp_clz" ) ) Specs.gmp_clz.default.
End gmp_clz.
End FnPtrSpec.

(*----- Function gmp_ctz -----*)

Definition gmp_ctz_safety_wit_1 :=
forall (x: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : ((Z.pow (2) (31)) <= ((Z.land x (-x)) * (Z.pow (2) (retval)) ))) (PreH4 : (((Z.land x (-x)) * (Z.pow (2) (retval)) ) < (Z.pow (2) (32)))) (PreH5 : (0 < x)) (PreH6 : (x <= UINT_MAX)),
  ((( &( "__ctz_c" ) )) # UInt  |-> retval)
  **  ((( &( "__ctz_x" ) )) # UInt  |-> x)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (31 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 31) ”
.

Definition gmp_ctz_return_wit_1 :=
(
forall (x: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : ((Z.pow (2) (31)) <= ((Z.land x (-x)) * (Z.pow (2) (retval)) ))) (PreH4 : (((Z.land x (-x)) * (Z.pow (2) (retval)) ) < (Z.pow (2) (32)))) (PreH5 : (0 < x)) (PreH6 : (x <= UINT_MAX)),
  TT && emp 
|--
  EX (odd: Z) ,
  “ (0 <= (31 - retval )) ”
  &&  “ ((31 - retval ) < 32) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (x = (odd * (Z.pow (2) ((31 - retval ))) )) ”
  &&  emp
) \/
(
forall (x: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : ((Z.pow (2) (31)) <= ((Z.land x (-x)) * (Z.pow (2) (retval)) ))) (PreH4 : (((Z.land x (-x)) * (Z.pow (2) (retval)) ) < (Z.pow (2) (32)))) (PreH5 : (0 < x)) (PreH6 : (x <= UINT_MAX)),
  TT && emp 
|--
  EX (odd: Z) ,
  “ (0 <= (31 - retval )) ”
  &&  “ ((31 - retval ) < 32) ”
  &&  “ (odd > 0) ”
  &&  “ ((odd % ( 2 ) ) = 1) ”
  &&  “ (x = (odd * (Z.pow (2) ((31 - retval ))) )) ”
  &&  emp
).

Definition gmp_ctz_partial_solve_wit_1_pure :=
(
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  ((( &( "__ctz_c" ) )) # UInt  |->_)
  **  ((( &( "__ctz_x" ) )) # UInt  |-> x)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ ((Z.land x (-x)) <= UINT_MAX) ”
  &&  “ (0 < (Z.land x (-x))) ”
) \/
(
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (0 < x)) (PreH3 : (x <= UINT_MAX)),
  ((( &( "__ctz_c" ) )) # UInt  |->_)
  **  ((( &( "__ctz_x" ) )) # UInt  |-> x)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (0 < (Z.land x (-x))) ”
  &&  “ ((Z.land x (-x)) <= UINT_MAX) ”
).

Definition gmp_ctz_partial_solve_wit_1_pure_split_goal_1 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (0 < x)) (PreH3 : (x <= UINT_MAX)),
  ((( &( "__ctz_c" ) )) # UInt  |->_)
  **  ((( &( "__ctz_x" ) )) # UInt  |-> x)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ (0 < (Z.land x (-x))) ”
.

Definition gmp_ctz_partial_solve_wit_1_pure_split_goal_2 :=
forall (x: Z)  (PreH1 : (x >= 0)) (PreH2 : (0 < x)) (PreH3 : (x <= UINT_MAX)),
  ((( &( "__ctz_c" ) )) # UInt  |->_)
  **  ((( &( "__ctz_x" ) )) # UInt  |-> x)
  **  ((( &( "x" ) )) # UInt  |-> x)
|--
  “ ((Z.land x (-x)) <= UINT_MAX) ”
.

Definition gmp_ctz_partial_solve_wit_1_aux :=
forall (x: Z)  (PreH1 : (0 < x)) (PreH2 : (x <= UINT_MAX)),
  TT && emp 
|--
  “ (0 < (Z.land x (-x))) ”
  &&  “ ((Z.land x (-x)) <= UINT_MAX) ”
  &&  “ (0 < x) ”
  &&  “ (x <= UINT_MAX) ”
  &&  emp
.

Definition gmp_ctz_partial_solve_wit_1 := gmp_ctz_partial_solve_wit_1_pure -> gmp_ctz_partial_solve_wit_1_aux.

(*----- Function mpn_gcd_11 -----*)

Definition mpn_gcd_11_safety_wit_1 :=
forall (u: Z) (v: Z)  (PreH1 : (0 <= u)) (PreH2 : (u <= UINT_MAX)) (PreH3 : (0 <= v)) (PreH4 : (v <= UINT_MAX)) (PreH5 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_gcd_11_safety_wit_2 :=
forall (u: Z) (v: Z)  (PreH1 : (u <> 0)) (PreH2 : (0 <= u)) (PreH3 : (u <= UINT_MAX)) (PreH4 : (0 <= v)) (PreH5 : (v <= UINT_MAX)) (PreH6 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_gcd_11_safety_wit_3 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH6 : (v <> 0)) (PreH7 : (u <> 0)) (PreH8 : (0 <= u)) (PreH9 : (u <= UINT_MAX)) (PreH10 : (0 <= v)) (PreH11 : (v <= UINT_MAX)) (PreH12 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |-> retval)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
|--
  “ (retval <= 31) ”
  &&  “ (0 <= retval) ”
.

Definition mpn_gcd_11_safety_wit_4 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH6 : (v <> 0)) (PreH7 : (u <> 0)) (PreH8 : (0 <= u)) (PreH9 : (u <= UINT_MAX)) (PreH10 : (0 <= v)) (PreH11 : (v <= UINT_MAX)) (PreH12 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |-> retval)
  **  ((( &( "u" ) )) # UInt  |-> (Z.shiftr u retval))
  **  ((( &( "v" ) )) # UInt  |-> v)
|--
  “ (retval <= 31) ”
  &&  “ (0 <= retval) ”
.

Definition mpn_gcd_11_safety_wit_5 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH6 : (v <> 0)) (PreH7 : (u <> 0)) (PreH8 : (0 <= u)) (PreH9 : (u <= UINT_MAX)) (PreH10 : (0 <= v)) (PreH11 : (v <= UINT_MAX)) (PreH12 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |-> retval)
  **  ((( &( "u" ) )) # UInt  |-> (Z.shiftr u retval))
  **  ((( &( "v" ) )) # UInt  |-> (Z.shiftr v retval))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_6 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval < 32)) (PreH3 : (odd > 0)) (PreH4 : ((odd % ( 2 ) ) = 1)) (PreH5 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH6 : (v <> 0)) (PreH7 : (u <> 0)) (PreH8 : (0 <= u)) (PreH9 : (u <= UINT_MAX)) (PreH10 : (0 <= v)) (PreH11 : (v <= UINT_MAX)) (PreH12 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |-> retval)
  **  ((( &( "u" ) )) # UInt  |-> (Z.shiftr u retval))
  **  ((( &( "v" ) )) # UInt  |-> (Z.shiftr v retval))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_gcd_11_safety_wit_7 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (0 <= shift)) (PreH2 : (shift < 32)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (0 < u_2)) (PreH8 : (u_2 <= UINT_MAX)) (PreH9 : (0 < v_2)) (PreH10 : (v_2 <= UINT_MAX)) (PreH11 : ((Z.land u_2 1) <> 0)) (PreH12 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_8 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (0 <= shift)) (PreH2 : (shift < 32)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (0 < u_2)) (PreH8 : (u_2 <= UINT_MAX)) (PreH9 : (0 < v_2)) (PreH10 : (v_2 <= UINT_MAX)) (PreH11 : ((Z.land u_2 1) <> 0)) (PreH12 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_gcd_11_safety_wit_9 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= 31) ”
  &&  “ (0 <= 1) ”
.

Definition mpn_gcd_11_safety_wit_10 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_11 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 > v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> (u_2 - v_2 ))
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= 31) ”
  &&  “ (0 <= 1) ”
.

Definition mpn_gcd_11_safety_wit_12 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 > v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> (u_2 - v_2 ))
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_13 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land u_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land v_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= 31) ”
  &&  “ (0 <= 1) ”
.

Definition mpn_gcd_11_safety_wit_14 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land u_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land v_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_15 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (0 <= shift)) (PreH2 : (shift < 32)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (0 < u_2)) (PreH8 : (u_2 <= UINT_MAX)) (PreH9 : (0 < v_2)) (PreH10 : (v_2 <= UINT_MAX)) (PreH11 : ((Z.land v_2 1) <> 0)) (PreH12 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_16 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (0 <= shift)) (PreH2 : (shift < 32)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (0 < u_2)) (PreH8 : (u_2 <= UINT_MAX)) (PreH9 : (0 < v_2)) (PreH10 : (v_2 <= UINT_MAX)) (PreH11 : ((Z.land v_2 1) <> 0)) (PreH12 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_gcd_11_safety_wit_17 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 <= v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> (v_2 - u_2 ))
|--
  “ (1 <= 31) ”
  &&  “ (0 <= 1) ”
.

Definition mpn_gcd_11_safety_wit_18 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 <= v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> (v_2 - u_2 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_19 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= 31) ”
  &&  “ (0 <= 1) ”
.

Definition mpn_gcd_11_safety_wit_20 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_21 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (0 <= shift)) (PreH2 : (shift < 32)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (0 < u_2)) (PreH8 : (u_2 <= UINT_MAX)) (PreH9 : (0 < v_2)) (PreH10 : (v_2 <= UINT_MAX)) (PreH11 : ((Z.land u_2 1) <> 0)) (PreH12 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition mpn_gcd_11_safety_wit_22 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (0 <= shift)) (PreH2 : (shift < 32)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : (0 < u_2)) (PreH8 : (u_2 <= UINT_MAX)) (PreH9 : (0 < v_2)) (PreH10 : (v_2 <= UINT_MAX)) (PreH11 : ((Z.land u_2 1) <> 0)) (PreH12 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpn_gcd_11_safety_wit_23 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 = v_2)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Z.land v_2 1) <> 0)) (PreH14 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((( &( "shift" ) )) # UInt  |-> shift)
  **  ((( &( "u" ) )) # UInt  |-> u_2)
  **  ((( &( "v" ) )) # UInt  |-> v_2)
|--
  “ (shift <= 31) ”
  &&  “ (0 <= shift) ”
.

Definition mpn_gcd_11_entail_wit_1_1 :=
(
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  TT && emp 
|--
  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr v retval)) ”
  &&  “ ((Z.shiftr v retval) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr u retval)) ”
  &&  “ ((Z.shiftr u retval) <= UINT_MAX) ”
  &&  “ ((Z.land (Z.shiftr v retval) 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (retval)) * (Zgcd ((Z.shiftr v retval)) ((Z.shiftr u retval))) )) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  TT && emp 
|--
  “ ((Zgcd (u) (v)) = ((Z.pow (2) (retval)) * (Zgcd ((Z.shiftr v retval)) ((Z.shiftr u retval))) )) ”
  &&  “ ((Z.land (Z.shiftr v retval) 1) <> 0) ”
  &&  “ ((Z.shiftr u retval) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr u retval)) ”
  &&  “ ((Z.shiftr v retval) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr v retval)) ”
  &&  emp
).

Definition mpn_gcd_11_entail_wit_1_1_split_goal_1 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  ((Zgcd (u) (v)) = ((Z.pow (2) (retval)) * (Zgcd ((Z.shiftr v retval)) ((Z.shiftr u retval))) ))
.

Definition mpn_gcd_11_entail_wit_1_1_split_goal_2 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  ((Z.land (Z.shiftr v retval) 1) <> 0)
.

Definition mpn_gcd_11_entail_wit_1_1_split_goal_3 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  ((Z.shiftr u retval) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_1_1_split_goal_4 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  (0 < (Z.shiftr u retval))
.

Definition mpn_gcd_11_entail_wit_1_1_split_goal_5 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  ((Z.shiftr v retval) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_1_1_split_goal_6 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  (0 < (Z.shiftr v retval))
.

Definition mpn_gcd_11_entail_wit_1_2 :=
(
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  TT && emp 
|--
  “ (0 <= retval) ”
  &&  “ (retval < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr u retval)) ”
  &&  “ ((Z.shiftr u retval) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr v retval)) ”
  &&  “ ((Z.shiftr v retval) <= UINT_MAX) ”
  &&  “ ((Z.land (Z.shiftr u retval) 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (retval)) * (Zgcd ((Z.shiftr u retval)) ((Z.shiftr v retval))) )) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  TT && emp 
|--
  “ ((Zgcd (u) (v)) = ((Z.pow (2) (retval)) * (Zgcd ((Z.shiftr u retval)) ((Z.shiftr v retval))) )) ”
  &&  “ ((Z.shiftr v retval) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr v retval)) ”
  &&  “ ((Z.shiftr u retval) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr u retval)) ”
  &&  emp
).

Definition mpn_gcd_11_entail_wit_1_2_split_goal_1 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  ((Zgcd (u) (v)) = ((Z.pow (2) (retval)) * (Zgcd ((Z.shiftr u retval)) ((Z.shiftr v retval))) ))
.

Definition mpn_gcd_11_entail_wit_1_2_split_goal_2 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  ((Z.shiftr v retval) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_1_2_split_goal_3 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  (0 < (Z.shiftr v retval))
.

Definition mpn_gcd_11_entail_wit_1_2_split_goal_4 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  ((Z.shiftr u retval) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_1_2_split_goal_5 :=
forall (u: Z) (v: Z) (retval: Z) (odd: Z)  (PreH1 : ((Z.land (Z.shiftr u retval) 1) <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval < 32)) (PreH4 : (odd > 0)) (PreH5 : ((odd % ( 2 ) ) = 1)) (PreH6 : ((Z.lor u v) = (odd * (Z.pow (2) (retval)) ))) (PreH7 : (v <> 0)) (PreH8 : (u <> 0)) (PreH9 : (0 <= u)) (PreH10 : (u <= UINT_MAX)) (PreH11 : (0 <= v)) (PreH12 : (v <= UINT_MAX)) (PreH13 : ((u + v ) > 0)),
  (0 < (Z.shiftr u retval))
.

Definition mpn_gcd_11_entail_wit_2 :=
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < u_2) ”
  &&  “ (u_2 <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr v_2 1)) ”
  &&  “ ((Z.shiftr v_2 1) <= UINT_MAX) ”
  &&  “ ((Z.land u_2 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr v_2 1))) )) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr v_2 1))) )) ”
  &&  “ ((Z.shiftr v_2 1) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr v_2 1)) ”
  &&  emp
).

Definition mpn_gcd_11_entail_wit_2_split_goal_1 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr v_2 1))) ))
.

Definition mpn_gcd_11_entail_wit_2_split_goal_2 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Z.shiftr v_2 1) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_2_split_goal_3 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  (0 < (Z.shiftr v_2 1))
.

Definition mpn_gcd_11_entail_wit_3 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) <> 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < u_2) ”
  &&  “ (u_2 <= UINT_MAX) ”
  &&  “ (0 < v_2) ”
  &&  “ (v_2 <= UINT_MAX) ”
  &&  “ ((Z.land u_2 1) <> 0) ”
  &&  “ ((Z.land v_2 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) )) ”
  &&  emp
.

Definition mpn_gcd_11_entail_wit_4 :=
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land u_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land v_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr u_2 1)) ”
  &&  “ ((Z.shiftr u_2 1) <= UINT_MAX) ”
  &&  “ (0 < v_2) ”
  &&  “ (v_2 <= UINT_MAX) ”
  &&  “ ((Z.land v_2 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd ((Z.shiftr u_2 1)) (v_2)) )) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land u_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land v_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd ((Z.shiftr u_2 1)) (v_2)) )) ”
  &&  “ ((Z.shiftr u_2 1) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr u_2 1)) ”
  &&  emp
).

Definition mpn_gcd_11_entail_wit_4_split_goal_1 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land u_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land v_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd ((Z.shiftr u_2 1)) (v_2)) ))
.

Definition mpn_gcd_11_entail_wit_4_split_goal_2 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land u_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land v_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Z.shiftr u_2 1) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_4_split_goal_3 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land u_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land v_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  (0 < (Z.shiftr u_2 1))
.

Definition mpn_gcd_11_entail_wit_5 :=
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 > v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr (u_2 - v_2 ) 1)) ”
  &&  “ ((Z.shiftr (u_2 - v_2 ) 1) <= UINT_MAX) ”
  &&  “ (0 < v_2) ”
  &&  “ (v_2 <= UINT_MAX) ”
  &&  “ ((Z.land v_2 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd ((Z.shiftr (u_2 - v_2 ) 1)) (v_2)) )) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 > v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd ((Z.shiftr (u_2 - v_2 ) 1)) (v_2)) )) ”
  &&  “ ((Z.shiftr (u_2 - v_2 ) 1) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr (u_2 - v_2 ) 1)) ”
  &&  emp
).

Definition mpn_gcd_11_entail_wit_5_split_goal_1 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 > v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd ((Z.shiftr (u_2 - v_2 ) 1)) (v_2)) ))
.

Definition mpn_gcd_11_entail_wit_5_split_goal_2 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 > v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Z.shiftr (u_2 - v_2 ) 1) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_5_split_goal_3 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 > v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  (0 < (Z.shiftr (u_2 - v_2 ) 1))
.

Definition mpn_gcd_11_entail_wit_6 :=
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < u_2) ”
  &&  “ (u_2 <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr v_2 1)) ”
  &&  “ ((Z.shiftr v_2 1) <= UINT_MAX) ”
  &&  “ ((Z.land u_2 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr v_2 1))) )) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr v_2 1))) )) ”
  &&  “ ((Z.shiftr v_2 1) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr v_2 1)) ”
  &&  emp
).

Definition mpn_gcd_11_entail_wit_6_split_goal_1 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr v_2 1))) ))
.

Definition mpn_gcd_11_entail_wit_6_split_goal_2 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Z.shiftr v_2 1) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_6_split_goal_3 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) = 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  (0 < (Z.shiftr v_2 1))
.

Definition mpn_gcd_11_entail_wit_7 :=
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 <= v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < u_2) ”
  &&  “ (u_2 <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr (v_2 - u_2 ) 1)) ”
  &&  “ ((Z.shiftr (v_2 - u_2 ) 1) <= UINT_MAX) ”
  &&  “ ((Z.land u_2 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr (v_2 - u_2 ) 1))) )) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 <= v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr (v_2 - u_2 ) 1))) )) ”
  &&  “ ((Z.shiftr (v_2 - u_2 ) 1) <= UINT_MAX) ”
  &&  “ (0 < (Z.shiftr (v_2 - u_2 ) 1)) ”
  &&  emp
).

Definition mpn_gcd_11_entail_wit_7_split_goal_1 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 <= v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) ((Z.shiftr (v_2 - u_2 ) 1))) ))
.

Definition mpn_gcd_11_entail_wit_7_split_goal_2 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 <= v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((Z.shiftr (v_2 - u_2 ) 1) <= UINT_MAX)
.

Definition mpn_gcd_11_entail_wit_7_split_goal_3 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 <= v_2)) (PreH2 : (u_2 <> v_2)) (PreH3 : (0 <= shift)) (PreH4 : (shift < 32)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : (0 < u_2)) (PreH10 : (u_2 <= UINT_MAX)) (PreH11 : (0 < v_2)) (PreH12 : (v_2 <= UINT_MAX)) (PreH13 : ((Z.land u_2 1) <> 0)) (PreH14 : ((Z.land v_2 1) <> 0)) (PreH15 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  (0 < (Z.shiftr (v_2 - u_2 ) 1))
.

Definition mpn_gcd_11_entail_wit_8_1 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land u_2 1) <> 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land v_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < u_2) ”
  &&  “ (u_2 <= UINT_MAX) ”
  &&  “ (0 < v_2) ”
  &&  “ (v_2 <= UINT_MAX) ”
  &&  “ ((Z.land u_2 1) <> 0) ”
  &&  “ ((Z.land v_2 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) )) ”
  &&  emp
.

Definition mpn_gcd_11_entail_wit_8_2 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : ((Z.land v_2 1) <> 0)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ (0 <= shift) ”
  &&  “ (shift < 32) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ (0 < u_2) ”
  &&  “ (u_2 <= UINT_MAX) ”
  &&  “ (0 < v_2) ”
  &&  “ (v_2 <= UINT_MAX) ”
  &&  “ ((Z.land u_2 1) <> 0) ”
  &&  “ ((Z.land v_2 1) <> 0) ”
  &&  “ ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) )) ”
  &&  emp
.

Definition mpn_gcd_11_return_wit_1 :=
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 = v_2)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Z.land v_2 1) <> 0)) (PreH14 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((Z.shiftl u_2 shift)) (32)) = (Zgcd (u) (v))) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 = v_2)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Z.land v_2 1) <> 0)) (PreH14 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  TT && emp 
|--
  “ ((unsigned_last_nbits ((Z.shiftl u_2 shift)) (32)) = (Zgcd (u) (v))) ”
  &&  emp
).

Definition mpn_gcd_11_return_wit_1_split_goal_1 :=
forall (u: Z) (v: Z) (shift: Z) (u_2: Z) (v_2: Z)  (PreH1 : (u_2 = v_2)) (PreH2 : (0 <= shift)) (PreH3 : (shift < 32)) (PreH4 : (0 <= u)) (PreH5 : (u <= UINT_MAX)) (PreH6 : (0 <= v)) (PreH7 : (v <= UINT_MAX)) (PreH8 : (0 < u_2)) (PreH9 : (u_2 <= UINT_MAX)) (PreH10 : (0 < v_2)) (PreH11 : (v_2 <= UINT_MAX)) (PreH12 : ((Z.land u_2 1) <> 0)) (PreH13 : ((Z.land v_2 1) <> 0)) (PreH14 : ((Zgcd (u) (v)) = ((Z.pow (2) (shift)) * (Zgcd (u_2) (v_2)) ))),
  ((unsigned_last_nbits ((Z.shiftl u_2 shift)) (32)) = (Zgcd (u) (v)))
.

Definition mpn_gcd_11_return_wit_2 :=
(
forall (u: Z) (v: Z)  (PreH1 : (v = 0)) (PreH2 : (u <> 0)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : ((u + v ) > 0)),
  TT && emp 
|--
  “ (u = (Zgcd (u) (v))) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z)  (PreH1 : (v = 0)) (PreH2 : (u <> 0)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : ((u + v ) > 0)),
  TT && emp 
|--
  “ (u = (Zgcd (u) (0))) ”
  &&  emp
).

Definition mpn_gcd_11_return_wit_2_split_goal_1 :=
forall (u: Z) (v: Z)  (PreH1 : (v = 0)) (PreH2 : (u <> 0)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : ((u + v ) > 0)),
  (u = (Zgcd (u) (0)))
.

Definition mpn_gcd_11_return_wit_3 :=
(
forall (u: Z) (v: Z)  (PreH1 : (u = 0)) (PreH2 : (0 <= u)) (PreH3 : (u <= UINT_MAX)) (PreH4 : (0 <= v)) (PreH5 : (v <= UINT_MAX)) (PreH6 : ((u + v ) > 0)),
  TT && emp 
|--
  “ (v = (Zgcd (u) (v))) ”
  &&  emp
) \/
(
forall (u: Z) (v: Z)  (PreH1 : (u = 0)) (PreH2 : (0 <= u)) (PreH3 : (u <= UINT_MAX)) (PreH4 : (0 <= v)) (PreH5 : (v <= UINT_MAX)) (PreH6 : ((u + v ) > 0)),
  TT && emp 
|--
  “ (v = (Zgcd (0) (v))) ”
  &&  emp
).

Definition mpn_gcd_11_return_wit_3_split_goal_1 :=
forall (u: Z) (v: Z)  (PreH1 : (u = 0)) (PreH2 : (0 <= u)) (PreH3 : (u <= UINT_MAX)) (PreH4 : (0 <= v)) (PreH5 : (v <= UINT_MAX)) (PreH6 : ((u + v ) > 0)),
  (v = (Zgcd (0) (v)))
.

Definition mpn_gcd_11_partial_solve_wit_1_pure :=
(
forall (u: Z) (v: Z)  (PreH1 : (v <> 0)) (PreH2 : (u <> 0)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
|--
  “ ((Z.lor u v) <= UINT_MAX) ”
  &&  “ (0 < (Z.lor u v)) ”
) \/
(
forall (u: Z) (v: Z)  (PreH1 : (v >= 0)) (PreH2 : (u >= 0)) (PreH3 : (v <> 0)) (PreH4 : (u <> 0)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
|--
  “ (0 < (Z.lor u v)) ”
  &&  “ ((Z.lor u v) <= UINT_MAX) ”
).

Definition mpn_gcd_11_partial_solve_wit_1_pure_split_goal_1 :=
forall (u: Z) (v: Z)  (PreH1 : (v >= 0)) (PreH2 : (u >= 0)) (PreH3 : (v <> 0)) (PreH4 : (u <> 0)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
|--
  “ (0 < (Z.lor u v)) ”
.

Definition mpn_gcd_11_partial_solve_wit_1_pure_split_goal_2 :=
forall (u: Z) (v: Z)  (PreH1 : (v >= 0)) (PreH2 : (u >= 0)) (PreH3 : (v <> 0)) (PreH4 : (u <> 0)) (PreH5 : (0 <= u)) (PreH6 : (u <= UINT_MAX)) (PreH7 : (0 <= v)) (PreH8 : (v <= UINT_MAX)) (PreH9 : ((u + v ) > 0)),
  ((( &( "shift" ) )) # UInt  |->_)
  **  ((( &( "u" ) )) # UInt  |-> u)
  **  ((( &( "v" ) )) # UInt  |-> v)
|--
  “ ((Z.lor u v) <= UINT_MAX) ”
.

Definition mpn_gcd_11_partial_solve_wit_1_aux :=
forall (u: Z) (v: Z)  (PreH1 : (v <> 0)) (PreH2 : (u <> 0)) (PreH3 : (0 <= u)) (PreH4 : (u <= UINT_MAX)) (PreH5 : (0 <= v)) (PreH6 : (v <= UINT_MAX)) (PreH7 : ((u + v ) > 0)),
  TT && emp 
|--
  “ (0 < (Z.lor u v)) ”
  &&  “ ((Z.lor u v) <= UINT_MAX) ”
  &&  “ (v <> 0) ”
  &&  “ (u <> 0) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= UINT_MAX) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= UINT_MAX) ”
  &&  “ ((u + v ) > 0) ”
  &&  emp
.

Definition mpn_gcd_11_partial_solve_wit_1 := mpn_gcd_11_partial_solve_wit_1_pure -> mpn_gcd_11_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_gmp_ctz_safety_wit_1 : gmp_ctz_safety_wit_1.
Axiom proof_of_gmp_ctz_return_wit_1 : gmp_ctz_return_wit_1.
Axiom proof_of_gmp_ctz_partial_solve_wit_1_pure : gmp_ctz_partial_solve_wit_1_pure.
Axiom proof_of_gmp_ctz_partial_solve_wit_1 : gmp_ctz_partial_solve_wit_1.
Axiom proof_of_mpn_gcd_11_safety_wit_1 : mpn_gcd_11_safety_wit_1.
Axiom proof_of_mpn_gcd_11_safety_wit_2 : mpn_gcd_11_safety_wit_2.
Axiom proof_of_mpn_gcd_11_safety_wit_3 : mpn_gcd_11_safety_wit_3.
Axiom proof_of_mpn_gcd_11_safety_wit_4 : mpn_gcd_11_safety_wit_4.
Axiom proof_of_mpn_gcd_11_safety_wit_5 : mpn_gcd_11_safety_wit_5.
Axiom proof_of_mpn_gcd_11_safety_wit_6 : mpn_gcd_11_safety_wit_6.
Axiom proof_of_mpn_gcd_11_safety_wit_7 : mpn_gcd_11_safety_wit_7.
Axiom proof_of_mpn_gcd_11_safety_wit_8 : mpn_gcd_11_safety_wit_8.
Axiom proof_of_mpn_gcd_11_safety_wit_9 : mpn_gcd_11_safety_wit_9.
Axiom proof_of_mpn_gcd_11_safety_wit_10 : mpn_gcd_11_safety_wit_10.
Axiom proof_of_mpn_gcd_11_safety_wit_11 : mpn_gcd_11_safety_wit_11.
Axiom proof_of_mpn_gcd_11_safety_wit_12 : mpn_gcd_11_safety_wit_12.
Axiom proof_of_mpn_gcd_11_safety_wit_13 : mpn_gcd_11_safety_wit_13.
Axiom proof_of_mpn_gcd_11_safety_wit_14 : mpn_gcd_11_safety_wit_14.
Axiom proof_of_mpn_gcd_11_safety_wit_15 : mpn_gcd_11_safety_wit_15.
Axiom proof_of_mpn_gcd_11_safety_wit_16 : mpn_gcd_11_safety_wit_16.
Axiom proof_of_mpn_gcd_11_safety_wit_17 : mpn_gcd_11_safety_wit_17.
Axiom proof_of_mpn_gcd_11_safety_wit_18 : mpn_gcd_11_safety_wit_18.
Axiom proof_of_mpn_gcd_11_safety_wit_19 : mpn_gcd_11_safety_wit_19.
Axiom proof_of_mpn_gcd_11_safety_wit_20 : mpn_gcd_11_safety_wit_20.
Axiom proof_of_mpn_gcd_11_safety_wit_21 : mpn_gcd_11_safety_wit_21.
Axiom proof_of_mpn_gcd_11_safety_wit_22 : mpn_gcd_11_safety_wit_22.
Axiom proof_of_mpn_gcd_11_safety_wit_23 : mpn_gcd_11_safety_wit_23.
Axiom proof_of_mpn_gcd_11_entail_wit_1_1 : mpn_gcd_11_entail_wit_1_1.
Axiom proof_of_mpn_gcd_11_entail_wit_1_2 : mpn_gcd_11_entail_wit_1_2.
Axiom proof_of_mpn_gcd_11_entail_wit_2 : mpn_gcd_11_entail_wit_2.
Axiom proof_of_mpn_gcd_11_entail_wit_3 : mpn_gcd_11_entail_wit_3.
Axiom proof_of_mpn_gcd_11_entail_wit_4 : mpn_gcd_11_entail_wit_4.
Axiom proof_of_mpn_gcd_11_entail_wit_5 : mpn_gcd_11_entail_wit_5.
Axiom proof_of_mpn_gcd_11_entail_wit_6 : mpn_gcd_11_entail_wit_6.
Axiom proof_of_mpn_gcd_11_entail_wit_7 : mpn_gcd_11_entail_wit_7.
Axiom proof_of_mpn_gcd_11_entail_wit_8_1 : mpn_gcd_11_entail_wit_8_1.
Axiom proof_of_mpn_gcd_11_entail_wit_8_2 : mpn_gcd_11_entail_wit_8_2.
Axiom proof_of_mpn_gcd_11_return_wit_1 : mpn_gcd_11_return_wit_1.
Axiom proof_of_mpn_gcd_11_return_wit_2 : mpn_gcd_11_return_wit_2.
Axiom proof_of_mpn_gcd_11_return_wit_3 : mpn_gcd_11_return_wit_3.
Axiom proof_of_mpn_gcd_11_partial_solve_wit_1_pure : mpn_gcd_11_partial_solve_wit_1_pure.
Axiom proof_of_mpn_gcd_11_partial_solve_wit_1 : mpn_gcd_11_partial_solve_wit_1.

End VC_Correct.
