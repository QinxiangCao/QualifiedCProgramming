From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.euler_theorem_inverse.euler_theorem_inverse_lib.
Local Open Scope sac.

Module Specs.
Module euler_theorem_inverse.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as value), (_ as modulus)) =>
  (“ (0 < value) ”
  &&  “ (value < modulus) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ ((Zgcd (value) (modulus)) = 1) ”
  &&  emp))
  (fun '((_ as value), (_ as modulus)) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (EulerTheoremInverse value modulus retval ) ”
  &&  emp))
  F.
End euler_theorem_inverse.
Module modular_power.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as base), ((_ as exponent), (_ as modulus))) =>
  (“ (0 <= base) ”
  &&  “ (base < modulus) ”
  &&  “ (0 <= exponent) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  emp))
  (fun '((_ as base), ((_ as exponent), (_ as modulus))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval < modulus) ”
  &&  “ (ModularPower base exponent modulus retval ) ”
  &&  emp))
  F.
End modular_power.
Module euler_phi.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun value =>
  (“ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  emp))
  (fun value retval =>
  (“ (1 <= retval) ”
  &&  “ (retval <= value) ”
  &&  “ (EulerPhi value retval ) ”
  &&  emp))
  F.
End euler_phi.
End Specs.

Module FnPtrSpec.
Module euler_theorem_inverse.
Definition default : Assertion :=
  func_ptr_spec ( &( "euler_theorem_inverse" ) ) Specs.euler_theorem_inverse.default.
End euler_theorem_inverse.
Module modular_power.
Definition default : Assertion :=
  func_ptr_spec ( &( "modular_power" ) ) Specs.modular_power.default.
End modular_power.
Module euler_phi.
Definition default : Assertion :=
  func_ptr_spec ( &( "euler_phi" ) ) Specs.euler_phi.default.
End euler_phi.
End FnPtrSpec.

(*----- Function euler_phi -----*)

Definition euler_phi_safety_wit_1 :=
forall (value: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)),
  ((( &( "factor" ) )) # Int  |->_)
  **  ((( &( "result" ) )) # Int  |-> value)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition euler_phi_safety_wit_2 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= factor)) (PreH8 : (factor <= 216)) (PreH9 : (EulerPhiProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((factor * factor ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (factor * factor )) ”
.

Definition euler_phi_safety_wit_3 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((factor * factor ) <= value_2)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((value_2 <> (INT_MIN)) \/ (factor <> (-1))) ”
  &&  “ (factor <> 0) ”
.

Definition euler_phi_safety_wit_4 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((factor * factor ) <= value_2)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition euler_phi_safety_wit_5 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= factor)) (PreH8 : (factor <= 216)) (PreH9 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((value_2 <> (INT_MIN)) \/ (factor <> (-1))) ”
  &&  “ (factor <> 0) ”
.

Definition euler_phi_safety_wit_6 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= factor)) (PreH8 : (factor <= 216)) (PreH9 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition euler_phi_safety_wit_7 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((value_2 <> (INT_MIN)) \/ (factor <> (-1))) ”
  &&  “ (factor <> 0) ”
.

Definition euler_phi_safety_wit_8 :=
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ (((result ÷ factor ) * (factor - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((result ÷ factor ) * (factor - 1 ) )) ”
) \/
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ (((result ÷ factor ) * (factor - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((result ÷ factor ) * (factor - 1 ) )) ”
).

Definition euler_phi_safety_wit_8_split_goal_1 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ (((result ÷ factor ) * (factor - 1 ) ) <= INT_MAX) ”
.

Definition euler_phi_safety_wit_8_split_goal_2 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((INT_MIN) <= ((result ÷ factor ) * (factor - 1 ) )) ”
.

Definition euler_phi_safety_wit_9 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((factor - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (factor - 1 )) ”
.

Definition euler_phi_safety_wit_10 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((result <> (INT_MIN)) \/ (factor <> (-1))) ”
  &&  “ (factor <> 0) ”
.

Definition euler_phi_safety_wit_11 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition euler_phi_safety_wit_12 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> ((result ÷ factor ) * (factor - 1 ) ))
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((factor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (factor + 1 )) ”
.

Definition euler_phi_safety_wit_13 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> ((result ÷ factor ) * (factor - 1 ) ))
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition euler_phi_safety_wit_14 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : ((factor * factor ) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ ((factor + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (factor + 1 )) ”
.

Definition euler_phi_safety_wit_15 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : ((factor * factor ) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "factor" ) )) # Int  |-> factor)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition euler_phi_safety_wit_16 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= frontier)) (PreH8 : (frontier <= 216)) (PreH9 : ((frontier * frontier ) > value_2)) (PreH10 : ((result % ( value_2 ) ) = 0)) (PreH11 : (1 <= (result ÷ value_2 ))) (PreH12 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH13 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH14 : (EulerPhiProgress value frontier value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition euler_phi_safety_wit_17 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)) (PreH3 : (1 <= value_2)) (PreH4 : (value_2 <= value)) (PreH5 : (1 <= result)) (PreH6 : (result <= value)) (PreH7 : (2 <= frontier)) (PreH8 : (frontier <= 216)) (PreH9 : ((frontier * frontier ) > value_2)) (PreH10 : (value_2 = 1)) (PreH11 : (EulerPhiProgress value frontier value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition euler_phi_safety_wit_18 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 <> 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : (value_2 = 1)) (PreH12 : (EulerPhiProgress value frontier value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ False ”
.

Definition euler_phi_safety_wit_19 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 <> 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (((result ÷ value_2 ) * (value_2 - 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((result ÷ value_2 ) * (value_2 - 1 ) )) ”
.

Definition euler_phi_safety_wit_20 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 <> 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((value_2 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value_2 - 1 )) ”
.

Definition euler_phi_safety_wit_21 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 <> 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((result <> (INT_MIN)) \/ (value_2 <> (-1))) ”
  &&  “ (value_2 <> 0) ”
.

Definition euler_phi_safety_wit_22 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 <> 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  ((( &( "value" ) )) # Int  |-> value_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition euler_phi_entail_wit_1 :=
(
forall (value: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)),
  TT && emp 
|--
  “ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= value) ”
  &&  “ (1 <= value) ”
  &&  “ (value <= value) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= 216) ”
  &&  “ (EulerPhiProgress value 2 value value ) ”
  &&  emp
) \/
(
forall (value: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)),
  TT && emp 
|--
  “ (EulerPhiProgress value 2 value value ) ”
  &&  emp
).

Definition euler_phi_entail_wit_1_split_goal_1 :=
forall (value: Z)  (PreH1 : (2 <= value)) (PreH2 : (value <= 46341)),
  (EulerPhiProgress value 2 value value )
.

Definition euler_phi_entail_wit_2 :=
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : ((factor * factor ) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result )),
  TT && emp 
|--
  “ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  “ (1 <= value_2) ”
  &&  “ (value_2 <= value) ”
  &&  “ (1 <= result) ”
  &&  “ (result <= value) ”
  &&  “ (2 <= factor) ”
  &&  “ (factor <= 216) ”
  &&  “ (EulerPhiRemovalProgress value factor value_2 result ) ”
  &&  emp
) \/
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : ((factor * factor ) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result )),
  TT && emp 
|--
  “ (EulerPhiRemovalProgress value factor value_2 result ) ”
  &&  emp
).

Definition euler_phi_entail_wit_2_split_goal_1 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : ((factor * factor ) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result )),
  (EulerPhiRemovalProgress value factor value_2 result )
.

Definition euler_phi_entail_wit_3 :=
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  TT && emp 
|--
  “ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  “ (1 <= (value_2 ÷ factor )) ”
  &&  “ ((value_2 ÷ factor ) <= value) ”
  &&  “ (1 <= result) ”
  &&  “ (result <= value) ”
  &&  “ (2 <= factor) ”
  &&  “ (factor <= 216) ”
  &&  “ (EulerPhiRemovalProgress value factor (value_2 ÷ factor ) result ) ”
  &&  emp
) \/
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  TT && emp 
|--
  “ (EulerPhiRemovalProgress value factor (value_2 ÷ factor ) result ) ”
  &&  “ ((value_2 ÷ factor ) <= value) ”
  &&  “ (1 <= (value_2 ÷ factor )) ”
  &&  emp
).

Definition euler_phi_entail_wit_3_split_goal_1 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  (EulerPhiRemovalProgress value factor (value_2 ÷ factor ) result )
.

Definition euler_phi_entail_wit_3_split_goal_2 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((value_2 ÷ factor ) <= value)
.

Definition euler_phi_entail_wit_3_split_goal_3 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) = 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  (1 <= (value_2 ÷ factor ))
.

Definition euler_phi_entail_wit_4_1 :=
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  TT && emp 
|--
  “ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  “ (1 <= value_2) ”
  &&  “ (value_2 <= value) ”
  &&  “ (1 <= ((result ÷ factor ) * (factor - 1 ) )) ”
  &&  “ (((result ÷ factor ) * (factor - 1 ) ) <= value) ”
  &&  “ (2 <= (factor + 1 )) ”
  &&  “ ((factor + 1 ) <= 216) ”
  &&  “ (EulerPhiProgress value (factor + 1 ) value_2 ((result ÷ factor ) * (factor - 1 ) ) ) ”
  &&  emp
) \/
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  TT && emp 
|--
  “ (EulerPhiProgress value (factor + 1 ) value_2 ((result ÷ factor ) * (factor - 1 ) ) ) ”
  &&  “ ((factor + 1 ) <= 216) ”
  &&  “ (((result ÷ factor ) * (factor - 1 ) ) <= value) ”
  &&  “ (1 <= ((result ÷ factor ) * (factor - 1 ) )) ”
  &&  emp
).

Definition euler_phi_entail_wit_4_1_split_goal_1 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  (EulerPhiProgress value (factor + 1 ) value_2 ((result ÷ factor ) * (factor - 1 ) ) )
.

Definition euler_phi_entail_wit_4_1_split_goal_2 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  ((factor + 1 ) <= 216)
.

Definition euler_phi_entail_wit_4_1_split_goal_3 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  (((result ÷ factor ) * (factor - 1 ) ) <= value)
.

Definition euler_phi_entail_wit_4_1_split_goal_4 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiRemovalProgress value factor value_2 result )),
  (1 <= ((result ÷ factor ) * (factor - 1 ) ))
.

Definition euler_phi_entail_wit_4_2 :=
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : ((factor * factor ) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result )),
  TT && emp 
|--
  “ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  “ (1 <= value_2) ”
  &&  “ (value_2 <= value) ”
  &&  “ (1 <= result) ”
  &&  “ (result <= value) ”
  &&  “ (2 <= (factor + 1 )) ”
  &&  “ ((factor + 1 ) <= 216) ”
  &&  “ (EulerPhiProgress value (factor + 1 ) value_2 result ) ”
  &&  emp
) \/
(
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : ((factor * factor ) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result )),
  TT && emp 
|--
  “ (EulerPhiProgress value (factor + 1 ) value_2 result ) ”
  &&  emp
).

Definition euler_phi_entail_wit_4_2_split_goal_1 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((value_2 % ( factor ) ) <> 0)) (PreH2 : ((factor * factor ) <= value_2)) (PreH3 : (2 <= value)) (PreH4 : (value <= 46341)) (PreH5 : (1 <= value_2)) (PreH6 : (value_2 <= value)) (PreH7 : (1 <= result)) (PreH8 : (result <= value)) (PreH9 : (2 <= factor)) (PreH10 : (factor <= 216)) (PreH11 : (EulerPhiProgress value factor value_2 result )),
  (EulerPhiProgress value (factor + 1 ) value_2 result )
.

Definition euler_phi_entail_wit_5 :=
forall (value: Z) (value_2: Z) (result: Z) (factor: Z)  (PreH1 : ((factor * factor ) > value_2)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= factor)) (PreH9 : (factor <= 216)) (PreH10 : (EulerPhiProgress value factor value_2 result )),
  TT && emp 
|--
  (EX (frontier: Z) ,
  “ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  “ (1 <= value_2) ”
  &&  “ (value_2 <= value) ”
  &&  “ (1 <= result) ”
  &&  “ (result <= value) ”
  &&  “ (2 <= frontier) ”
  &&  “ (frontier <= 216) ”
  &&  “ ((frontier * frontier ) > value_2) ”
  &&  “ ((result % ( value_2 ) ) = 0) ”
  &&  “ (1 <= (result ÷ value_2 )) ”
  &&  “ (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) )) ”
  &&  “ (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value) ”
  &&  “ (EulerPhiProgress value frontier value_2 result ) ”
  &&  emp)
  ||
  (EX (frontier: Z) ,
  “ (2 <= value) ”
  &&  “ (value <= 46341) ”
  &&  “ (1 <= value_2) ”
  &&  “ (value_2 <= value) ”
  &&  “ (1 <= result) ”
  &&  “ (result <= value) ”
  &&  “ (2 <= frontier) ”
  &&  “ (frontier <= 216) ”
  &&  “ ((frontier * frontier ) > value_2) ”
  &&  “ (value_2 = 1) ”
  &&  “ (EulerPhiProgress value frontier value_2 result ) ”
  &&  emp)
.

Definition euler_phi_return_wit_1 :=
(
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 <> 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  TT && emp 
|--
  “ (1 <= ((result ÷ value_2 ) * (value_2 - 1 ) )) ”
  &&  “ (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value) ”
  &&  “ (EulerPhi value ((result ÷ value_2 ) * (value_2 - 1 ) ) ) ”
  &&  emp
) \/
(
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 <> 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  TT && emp 
|--
  “ (EulerPhi value ((result ÷ value_2 ) * (value_2 - 1 ) ) ) ”
  &&  emp
).

Definition euler_phi_return_wit_1_split_goal_1 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 <> 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  (EulerPhi value ((result ÷ value_2 ) * (value_2 - 1 ) ) )
.

Definition euler_phi_return_wit_2 :=
(
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  TT && emp 
|--
  “ (1 <= result) ”
  &&  “ (result <= value) ”
  &&  “ (EulerPhi value result ) ”
  &&  emp
) \/
(
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  TT && emp 
|--
  “ (EulerPhi value result ) ”
  &&  emp
).

Definition euler_phi_return_wit_2_split_goal_1 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : ((result % ( value_2 ) ) = 0)) (PreH12 : (1 <= (result ÷ value_2 ))) (PreH13 : (0 <= ((result ÷ value_2 ) * (value_2 - 1 ) ))) (PreH14 : (((result ÷ value_2 ) * (value_2 - 1 ) ) <= value)) (PreH15 : (EulerPhiProgress value frontier value_2 result )),
  (EulerPhi value result )
.

Definition euler_phi_return_wit_3 :=
(
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : (value_2 = 1)) (PreH12 : (EulerPhiProgress value frontier value_2 result )),
  TT && emp 
|--
  “ (1 <= result) ”
  &&  “ (result <= value) ”
  &&  “ (EulerPhi value result ) ”
  &&  emp
) \/
(
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : (value_2 = 1)) (PreH12 : (EulerPhiProgress value frontier value_2 result )),
  TT && emp 
|--
  “ (EulerPhi value result ) ”
  &&  emp
).

Definition euler_phi_return_wit_3_split_goal_1 :=
forall (value: Z) (frontier: Z) (value_2: Z) (result: Z)  (PreH1 : (value_2 = 1)) (PreH2 : (2 <= value)) (PreH3 : (value <= 46341)) (PreH4 : (1 <= value_2)) (PreH5 : (value_2 <= value)) (PreH6 : (1 <= result)) (PreH7 : (result <= value)) (PreH8 : (2 <= frontier)) (PreH9 : (frontier <= 216)) (PreH10 : ((frontier * frontier ) > value_2)) (PreH11 : (value_2 = 1)) (PreH12 : (EulerPhiProgress value frontier value_2 result )),
  (EulerPhi value result )
.

(*----- Function modular_power -----*)

Definition modular_power_safety_wit_1 :=
forall (base: Z) (exponent: Z) (modulus: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < modulus)) (PreH3 : (0 <= exponent)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 46341)),
  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Int  |-> base)
  **  ((( &( "exponent" ) )) # Int  |-> exponent)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_power_safety_wit_2 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (2 <= modulus)) (PreH2 : (modulus <= 46341)) (PreH3 : (0 <= base_2)) (PreH4 : (base_2 < modulus)) (PreH5 : (0 <= exponent_2)) (PreH6 : (0 <= result)) (PreH7 : (result < modulus)) (PreH8 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition modular_power_safety_wit_3 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 > 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : (0 <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : (0 <= exponent_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((exponent_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_power_safety_wit_4 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 > 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : (0 <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : (0 <= exponent_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_power_safety_wit_5 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 > 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : (0 <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : (0 <= exponent_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition modular_power_safety_wit_6 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (((result * base_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_power_safety_wit_7 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((result * base_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (result * base_2 )) ”
.

Definition modular_power_safety_wit_8 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> ((result * base_2 ) % ( modulus ) ))
|--
  “ (((base_2 * base_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_power_safety_wit_9 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> ((result * base_2 ) % ( modulus ) ))
|--
  “ ((base_2 * base_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (base_2 * base_2 )) ”
.

Definition modular_power_safety_wit_10 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (((base_2 * base_2 ) <> (INT_MIN)) \/ (modulus <> (-1))) ”
  &&  “ (modulus <> 0) ”
.

Definition modular_power_safety_wit_11 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> base_2)
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((base_2 * base_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (base_2 * base_2 )) ”
.

Definition modular_power_safety_wit_12 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> ((base_2 * base_2 ) % ( modulus ) ))
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> ((result * base_2 ) % ( modulus ) ))
|--
  “ ((exponent_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_power_safety_wit_13 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> ((base_2 * base_2 ) % ( modulus ) ))
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> ((result * base_2 ) % ( modulus ) ))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_power_safety_wit_14 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> ((base_2 * base_2 ) % ( modulus ) ))
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ ((exponent_2 <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition modular_power_safety_wit_15 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  ((( &( "modulus" ) )) # Int  |-> modulus)
  **  ((( &( "base" ) )) # Int  |-> ((base_2 * base_2 ) % ( modulus ) ))
  **  ((( &( "exponent" ) )) # Int  |-> exponent_2)
  **  ((( &( "result" ) )) # Int  |-> result)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition modular_power_entail_wit_1 :=
(
forall (base: Z) (exponent: Z) (modulus: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < modulus)) (PreH3 : (0 <= exponent)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 46341)),
  TT && emp 
|--
  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ (0 <= base) ”
  &&  “ (base < modulus) ”
  &&  “ (0 <= exponent) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 < modulus) ”
  &&  “ (EulerModularPowerProgress base exponent modulus base exponent 1 ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (modulus: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < modulus)) (PreH3 : (0 <= exponent)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 46341)),
  TT && emp 
|--
  “ (EulerModularPowerProgress base exponent modulus base exponent 1 ) ”
  &&  emp
).

Definition modular_power_entail_wit_1_split_goal_1 :=
forall (base: Z) (exponent: Z) (modulus: Z)  (PreH1 : (0 <= base)) (PreH2 : (base < modulus)) (PreH3 : (0 <= exponent)) (PreH4 : (2 <= modulus)) (PreH5 : (modulus <= 46341)),
  (EulerModularPowerProgress base exponent modulus base exponent 1 )
.

Definition modular_power_entail_wit_2_1 :=
(
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  TT && emp 
|--
  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ (0 <= ((base_2 * base_2 ) % ( modulus ) )) ”
  &&  “ (((base_2 * base_2 ) % ( modulus ) ) < modulus) ”
  &&  “ (0 <= (exponent_2 ÷ 2 )) ”
  &&  “ (0 <= ((result * base_2 ) % ( modulus ) )) ”
  &&  “ (((result * base_2 ) % ( modulus ) ) < modulus) ”
  &&  “ (EulerModularPowerProgress base exponent modulus ((base_2 * base_2 ) % ( modulus ) ) (exponent_2 ÷ 2 ) ((result * base_2 ) % ( modulus ) ) ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  TT && emp 
|--
  “ (EulerModularPowerProgress base exponent modulus ((base_2 * base_2 ) % ( modulus ) ) (exponent_2 ÷ 2 ) ((result * base_2 ) % ( modulus ) ) ) ”
  &&  “ (((result * base_2 ) % ( modulus ) ) < modulus) ”
  &&  “ (0 <= ((result * base_2 ) % ( modulus ) )) ”
  &&  “ (0 <= (exponent_2 ÷ 2 )) ”
  &&  “ (((base_2 * base_2 ) % ( modulus ) ) < modulus) ”
  &&  “ (0 <= ((base_2 * base_2 ) % ( modulus ) )) ”
  &&  emp
).

Definition modular_power_entail_wit_2_1_split_goal_1 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (EulerModularPowerProgress base exponent modulus ((base_2 * base_2 ) % ( modulus ) ) (exponent_2 ÷ 2 ) ((result * base_2 ) % ( modulus ) ) )
.

Definition modular_power_entail_wit_2_1_split_goal_2 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (((result * base_2 ) % ( modulus ) ) < modulus)
.

Definition modular_power_entail_wit_2_1_split_goal_3 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (0 <= ((result * base_2 ) % ( modulus ) ))
.

Definition modular_power_entail_wit_2_1_split_goal_4 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (0 <= (exponent_2 ÷ 2 ))
.

Definition modular_power_entail_wit_2_1_split_goal_5 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (((base_2 * base_2 ) % ( modulus ) ) < modulus)
.

Definition modular_power_entail_wit_2_1_split_goal_6 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) = 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (0 <= ((base_2 * base_2 ) % ( modulus ) ))
.

Definition modular_power_entail_wit_2_2 :=
(
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  TT && emp 
|--
  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ (0 <= ((base_2 * base_2 ) % ( modulus ) )) ”
  &&  “ (((base_2 * base_2 ) % ( modulus ) ) < modulus) ”
  &&  “ (0 <= (exponent_2 ÷ 2 )) ”
  &&  “ (0 <= result) ”
  &&  “ (result < modulus) ”
  &&  “ (EulerModularPowerProgress base exponent modulus ((base_2 * base_2 ) % ( modulus ) ) (exponent_2 ÷ 2 ) result ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  TT && emp 
|--
  “ (EulerModularPowerProgress base exponent modulus ((base_2 * base_2 ) % ( modulus ) ) (exponent_2 ÷ 2 ) result ) ”
  &&  “ (0 <= (exponent_2 ÷ 2 )) ”
  &&  “ (((base_2 * base_2 ) % ( modulus ) ) < modulus) ”
  &&  “ (0 <= ((base_2 * base_2 ) % ( modulus ) )) ”
  &&  emp
).

Definition modular_power_entail_wit_2_2_split_goal_1 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (EulerModularPowerProgress base exponent modulus ((base_2 * base_2 ) % ( modulus ) ) (exponent_2 ÷ 2 ) result )
.

Definition modular_power_entail_wit_2_2_split_goal_2 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (0 <= (exponent_2 ÷ 2 ))
.

Definition modular_power_entail_wit_2_2_split_goal_3 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (((base_2 * base_2 ) % ( modulus ) ) < modulus)
.

Definition modular_power_entail_wit_2_2_split_goal_4 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : ((exponent_2 % ( 2 ) ) <> 1)) (PreH2 : (exponent_2 > 0)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : (0 <= base_2)) (PreH6 : (base_2 < modulus)) (PreH7 : (0 <= exponent_2)) (PreH8 : (0 <= result)) (PreH9 : (result < modulus)) (PreH10 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (0 <= ((base_2 * base_2 ) % ( modulus ) ))
.

Definition modular_power_return_wit_1 :=
(
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 <= 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : (0 <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : (0 <= exponent_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  TT && emp 
|--
  “ (0 <= result) ”
  &&  “ (result < modulus) ”
  &&  “ (ModularPower base exponent modulus result ) ”
  &&  emp
) \/
(
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 <= 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : (0 <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : (0 <= exponent_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  TT && emp 
|--
  “ (ModularPower base exponent modulus result ) ”
  &&  emp
).

Definition modular_power_return_wit_1_split_goal_1 :=
forall (base: Z) (exponent: Z) (modulus: Z) (base_2: Z) (exponent_2: Z) (result: Z)  (PreH1 : (exponent_2 <= 0)) (PreH2 : (2 <= modulus)) (PreH3 : (modulus <= 46341)) (PreH4 : (0 <= base_2)) (PreH5 : (base_2 < modulus)) (PreH6 : (0 <= exponent_2)) (PreH7 : (0 <= result)) (PreH8 : (result < modulus)) (PreH9 : (EulerModularPowerProgress base exponent modulus base_2 exponent_2 result )),
  (ModularPower base exponent modulus result )
.

(*----- Function euler_theorem_inverse -----*)

Definition euler_theorem_inverse_safety_wit_1 :=
forall (value: Z) (modulus: Z) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= modulus)) (PreH3 : (EulerPhi modulus retval )) (PreH4 : (0 < value)) (PreH5 : (value < modulus)) (PreH6 : (2 <= modulus)) (PreH7 : (modulus <= 46341)) (PreH8 : ((Zgcd (value) (modulus)) = 1)),
  ((( &( "exponent" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition euler_theorem_inverse_safety_wit_2 :=
forall (value: Z) (modulus: Z) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= modulus)) (PreH3 : (EulerPhi modulus retval )) (PreH4 : (0 < value)) (PreH5 : (value < modulus)) (PreH6 : (2 <= modulus)) (PreH7 : (modulus <= 46341)) (PreH8 : ((Zgcd (value) (modulus)) = 1)),
  ((( &( "exponent" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "modulus" ) )) # Int  |-> modulus)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition euler_theorem_inverse_return_wit_1 :=
(
forall (value: Z) (modulus: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < modulus)) (PreH3 : (ModularPower value (retval - 1 ) modulus retval_2 )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= modulus)) (PreH6 : (EulerPhi modulus retval )) (PreH7 : (0 < value)) (PreH8 : (value < modulus)) (PreH9 : (2 <= modulus)) (PreH10 : (modulus <= 46341)) (PreH11 : ((Zgcd (value) (modulus)) = 1)),
  TT && emp 
|--
  “ (0 <= retval_2) ”
  &&  “ (retval_2 < modulus) ”
  &&  “ (EulerTheoremInverse value modulus retval_2 ) ”
  &&  emp
) \/
(
forall (value: Z) (modulus: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < modulus)) (PreH3 : (ModularPower value (retval - 1 ) modulus retval_2 )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= modulus)) (PreH6 : (EulerPhi modulus retval )) (PreH7 : (0 < value)) (PreH8 : (value < modulus)) (PreH9 : (2 <= modulus)) (PreH10 : (modulus <= 46341)) (PreH11 : ((Zgcd (value) (modulus)) = 1)),
  TT && emp 
|--
  “ (EulerTheoremInverse value modulus retval_2 ) ”
  &&  emp
).

Definition euler_theorem_inverse_return_wit_1_split_goal_1 :=
forall (value: Z) (modulus: Z) (retval: Z) (retval_2: Z)  (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 < modulus)) (PreH3 : (ModularPower value (retval - 1 ) modulus retval_2 )) (PreH4 : (1 <= retval)) (PreH5 : (retval <= modulus)) (PreH6 : (EulerPhi modulus retval )) (PreH7 : (0 < value)) (PreH8 : (value < modulus)) (PreH9 : (2 <= modulus)) (PreH10 : (modulus <= 46341)) (PreH11 : ((Zgcd (value) (modulus)) = 1)),
  (EulerTheoremInverse value modulus retval_2 )
.

Definition euler_theorem_inverse_partial_solve_wit_1 :=
forall (value: Z) (modulus: Z)  (PreH1 : (0 < value)) (PreH2 : (value < modulus)) (PreH3 : (2 <= modulus)) (PreH4 : (modulus <= 46341)) (PreH5 : ((Zgcd (value) (modulus)) = 1)),
  TT && emp 
|--
  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ (0 < value) ”
  &&  “ (value < modulus) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ ((Zgcd (value) (modulus)) = 1) ”
  &&  emp
.

Definition euler_theorem_inverse_partial_solve_wit_2 :=
forall (value: Z) (modulus: Z) (retval: Z)  (PreH1 : (1 <= retval)) (PreH2 : (retval <= modulus)) (PreH3 : (EulerPhi modulus retval )) (PreH4 : (0 < value)) (PreH5 : (value < modulus)) (PreH6 : (2 <= modulus)) (PreH7 : (modulus <= 46341)) (PreH8 : ((Zgcd (value) (modulus)) = 1)),
  TT && emp 
|--
  “ (0 <= value) ”
  &&  “ (value < modulus) ”
  &&  “ (0 <= (retval - 1 )) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= modulus) ”
  &&  “ (EulerPhi modulus retval ) ”
  &&  “ (0 < value) ”
  &&  “ (value < modulus) ”
  &&  “ (2 <= modulus) ”
  &&  “ (modulus <= 46341) ”
  &&  “ ((Zgcd (value) (modulus)) = 1) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_euler_phi_safety_wit_1 : euler_phi_safety_wit_1.
Axiom proof_of_euler_phi_safety_wit_2 : euler_phi_safety_wit_2.
Axiom proof_of_euler_phi_safety_wit_3 : euler_phi_safety_wit_3.
Axiom proof_of_euler_phi_safety_wit_4 : euler_phi_safety_wit_4.
Axiom proof_of_euler_phi_safety_wit_5 : euler_phi_safety_wit_5.
Axiom proof_of_euler_phi_safety_wit_6 : euler_phi_safety_wit_6.
Axiom proof_of_euler_phi_safety_wit_7 : euler_phi_safety_wit_7.
Axiom proof_of_euler_phi_safety_wit_8 : euler_phi_safety_wit_8.
Axiom proof_of_euler_phi_safety_wit_9 : euler_phi_safety_wit_9.
Axiom proof_of_euler_phi_safety_wit_10 : euler_phi_safety_wit_10.
Axiom proof_of_euler_phi_safety_wit_11 : euler_phi_safety_wit_11.
Axiom proof_of_euler_phi_safety_wit_12 : euler_phi_safety_wit_12.
Axiom proof_of_euler_phi_safety_wit_13 : euler_phi_safety_wit_13.
Axiom proof_of_euler_phi_safety_wit_14 : euler_phi_safety_wit_14.
Axiom proof_of_euler_phi_safety_wit_15 : euler_phi_safety_wit_15.
Axiom proof_of_euler_phi_safety_wit_16 : euler_phi_safety_wit_16.
Axiom proof_of_euler_phi_safety_wit_17 : euler_phi_safety_wit_17.
Axiom proof_of_euler_phi_safety_wit_18 : euler_phi_safety_wit_18.
Axiom proof_of_euler_phi_safety_wit_19 : euler_phi_safety_wit_19.
Axiom proof_of_euler_phi_safety_wit_20 : euler_phi_safety_wit_20.
Axiom proof_of_euler_phi_safety_wit_21 : euler_phi_safety_wit_21.
Axiom proof_of_euler_phi_safety_wit_22 : euler_phi_safety_wit_22.
Axiom proof_of_euler_phi_entail_wit_1 : euler_phi_entail_wit_1.
Axiom proof_of_euler_phi_entail_wit_2 : euler_phi_entail_wit_2.
Axiom proof_of_euler_phi_entail_wit_3 : euler_phi_entail_wit_3.
Axiom proof_of_euler_phi_entail_wit_4_1 : euler_phi_entail_wit_4_1.
Axiom proof_of_euler_phi_entail_wit_4_2 : euler_phi_entail_wit_4_2.
Axiom proof_of_euler_phi_entail_wit_5 : euler_phi_entail_wit_5.
Axiom proof_of_euler_phi_return_wit_1 : euler_phi_return_wit_1.
Axiom proof_of_euler_phi_return_wit_2 : euler_phi_return_wit_2.
Axiom proof_of_euler_phi_return_wit_3 : euler_phi_return_wit_3.
Axiom proof_of_modular_power_safety_wit_1 : modular_power_safety_wit_1.
Axiom proof_of_modular_power_safety_wit_2 : modular_power_safety_wit_2.
Axiom proof_of_modular_power_safety_wit_3 : modular_power_safety_wit_3.
Axiom proof_of_modular_power_safety_wit_4 : modular_power_safety_wit_4.
Axiom proof_of_modular_power_safety_wit_5 : modular_power_safety_wit_5.
Axiom proof_of_modular_power_safety_wit_6 : modular_power_safety_wit_6.
Axiom proof_of_modular_power_safety_wit_7 : modular_power_safety_wit_7.
Axiom proof_of_modular_power_safety_wit_8 : modular_power_safety_wit_8.
Axiom proof_of_modular_power_safety_wit_9 : modular_power_safety_wit_9.
Axiom proof_of_modular_power_safety_wit_10 : modular_power_safety_wit_10.
Axiom proof_of_modular_power_safety_wit_11 : modular_power_safety_wit_11.
Axiom proof_of_modular_power_safety_wit_12 : modular_power_safety_wit_12.
Axiom proof_of_modular_power_safety_wit_13 : modular_power_safety_wit_13.
Axiom proof_of_modular_power_safety_wit_14 : modular_power_safety_wit_14.
Axiom proof_of_modular_power_safety_wit_15 : modular_power_safety_wit_15.
Axiom proof_of_modular_power_entail_wit_1 : modular_power_entail_wit_1.
Axiom proof_of_modular_power_entail_wit_2_1 : modular_power_entail_wit_2_1.
Axiom proof_of_modular_power_entail_wit_2_2 : modular_power_entail_wit_2_2.
Axiom proof_of_modular_power_return_wit_1 : modular_power_return_wit_1.
Axiom proof_of_euler_theorem_inverse_safety_wit_1 : euler_theorem_inverse_safety_wit_1.
Axiom proof_of_euler_theorem_inverse_safety_wit_2 : euler_theorem_inverse_safety_wit_2.
Axiom proof_of_euler_theorem_inverse_return_wit_1 : euler_theorem_inverse_return_wit_1.
Axiom proof_of_euler_theorem_inverse_partial_solve_wit_1 : euler_theorem_inverse_partial_solve_wit_1.
Axiom proof_of_euler_theorem_inverse_partial_solve_wit_2 : euler_theorem_inverse_partial_solve_wit_2.

End VC_Correct.
