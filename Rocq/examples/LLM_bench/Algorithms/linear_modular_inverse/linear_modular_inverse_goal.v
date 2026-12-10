From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_lib.
Local Open Scope sac.

Module Specs.
Module linear_modular_inverse.
Definition default : naive_C_Rules.Spec ([i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([i32;  * i32], void)%ctype
  (fun '((_ as p), (_ as inverse)) =>
  (“ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  (IntArray.undef_seg inverse 1 p )))
  (fun '((_ as p), (_ as inverse)) (_ : unit) =>
  (EX (values: (@list Z)) ,
  “ (ModularInversePrefix p p values ) ”
  &&  (IntArray.seg inverse 1 p values )))
  F.
End linear_modular_inverse.
End Specs.

Module FnPtrSpec.
Module linear_modular_inverse.
Definition default : Assertion :=
  func_ptr_spec ( &( "linear_modular_inverse" ) ) Specs.linear_modular_inverse.default.
End linear_modular_inverse.
End FnPtrSpec.

(*----- Function linear_modular_inverse -----*)

Definition linear_modular_inverse_safety_wit_1 :=
forall (p: Z) (inverse: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  (IntArray.undef_seg inverse 1 p )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition linear_modular_inverse_safety_wit_2 :=
forall (p: Z) (inverse: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  (IntArray.undef_seg inverse 1 p )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition linear_modular_inverse_safety_wit_3 :=
forall (p: Z) (inverse: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)),
  ((( &( "i" ) )) # Int  |->_)
  **  (((inverse + (1 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg inverse (1 + 1 ) p )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition linear_modular_inverse_safety_wit_4 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  ((( &( "quotient" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg inverse 1 i values )
  **  (IntArray.undef_seg inverse i p )
|--
  “ ((p <> (INT_MIN)) \/ (i <> (-1))) ”
  &&  “ (i <> 0) ”
.

Definition linear_modular_inverse_safety_wit_5 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  ((( &( "remainder" ) )) # Int  |->_)
  **  ((( &( "quotient" ) )) # Int  |-> (p ÷ i ))
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg inverse 1 i values )
  **  (IntArray.undef_seg inverse i p )
|--
  “ ((p <> (INT_MIN)) \/ (i <> (-1))) ”
  &&  “ (i <> 0) ”
.

Definition linear_modular_inverse_safety_wit_6 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 i values )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "quotient" ) )) # Int  |-> quotient)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.undef_seg inverse i p )
|--
  “ ((((p - quotient ) * (Znth (remainder - 1 ) values 0) ) <> (INT_MIN)) \/ (p <> (-1))) ”
  &&  “ (p <> 0) ”
.

Definition linear_modular_inverse_safety_wit_7 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 i values )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "quotient" ) )) # Int  |-> quotient)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.undef_seg inverse i p )
|--
  “ (((p - quotient ) * (Znth (remainder - 1 ) values 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((p - quotient ) * (Znth (remainder - 1 ) values 0) )) ”
.

Definition linear_modular_inverse_safety_wit_8 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "quotient" ) )) # Int  |-> quotient)
  **  ((( &( "remainder" ) )) # Int  |-> remainder)
  **  (IntArray.seg inverse 1 i values )
  **  (IntArray.undef_seg inverse i p )
|--
  “ ((p - quotient ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - quotient )) ”
.

Definition linear_modular_inverse_safety_wit_9 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 (i + 1 ) ((@app Z) (values) (((@cons Z) ((((p - quotient ) * (Znth (remainder - 1 ) values 0) ) % ( p ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg inverse (i + 1 ) p )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition linear_modular_inverse_safety_wit_10 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 (i + 1 ) ((@app Z) (values) (((@cons Z) ((((p - quotient ) * (Znth (remainder - 1 ) values 0) ) % ( p ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg inverse (i + 1 ) p )
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "inverse" ) )) # Ptr  |-> inverse)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition linear_modular_inverse_entail_wit_1 :=
(
forall (p: Z) (inverse: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)),
  (((inverse + (1 * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.undef_seg inverse (1 + 1 ) p )
|--
  EX (values: (@list Z)) ,
  “ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= p) ”
  &&  “ (((@Zlength Z) (values)) = (2 - 1 )) ”
  &&  “ (ModularInversePrefix p 2 values ) ”
  &&  (IntArray.seg inverse 1 2 values )
  **  (IntArray.undef_seg inverse 2 p )
) \/
(
forall (p: Z) (inverse: Z)  (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : (PrimeForLinearInverse p )) (PreH4 : (2 <= p)) (PreH5 : (p <= 46340)),
  (((inverse + (1 * sizeof(INT)))) # Int  |-> 1)
|--
  EX (values: (@list Z)) ,
  “ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= p) ”
  &&  “ (((@Zlength Z) (values)) = (2 - 1 )) ”
  &&  “ (ModularInversePrefix p 2 values ) ”
  &&  (IntArray.seg inverse 1 2 values )
).

Definition linear_modular_inverse_entail_wit_2 :=
(
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 i values )
  **  (IntArray.undef_seg inverse i p )
|--
  EX (values_2: (@list Z)) ,
  “ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i < p) ”
  &&  “ ((p ÷ i ) = (p ÷ i )) ”
  &&  “ ((p % ( i ) ) = (p % ( i ) )) ”
  &&  “ (1 <= (p % ( i ) )) ”
  &&  “ ((p % ( i ) ) < i) ”
  &&  “ (0 < (p - (p ÷ i ) )) ”
  &&  “ ((p - (p ÷ i ) ) < p) ”
  &&  “ (0 < (Znth ((p % ( i ) ) - 1 ) values_2 0)) ”
  &&  “ ((Znth ((p % ( i ) ) - 1 ) values_2 0) < p) ”
  &&  “ (((@Zlength Z) (values_2)) = (i - 1 )) ”
  &&  “ (ModularInversePrefix p i values_2 ) ”
  &&  (IntArray.seg inverse 1 i values_2 )
  **  (IntArray.undef_seg inverse i p )
) \/
(
forall (p: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  TT && emp 
|--
  “ ((Znth ((p % ( i ) ) - 1 ) values 0) < p) ”
  &&  “ (0 < (Znth ((p % ( i ) ) - 1 ) values 0)) ”
  &&  “ ((p - (p ÷ i ) ) < p) ”
  &&  “ (0 < (p - (p ÷ i ) )) ”
  &&  “ ((p % ( i ) ) < i) ”
  &&  “ (1 <= (p % ( i ) )) ”
  &&  emp
).

Definition linear_modular_inverse_entail_wit_2_split_goal_1 :=
forall (p: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  ((Znth ((p % ( i ) ) - 1 ) values 0) < p)
.

Definition linear_modular_inverse_entail_wit_2_split_goal_2 :=
forall (p: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  (0 < (Znth ((p % ( i ) ) - 1 ) values 0))
.

Definition linear_modular_inverse_entail_wit_2_split_goal_3 :=
forall (p: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  ((p - (p ÷ i ) ) < p)
.

Definition linear_modular_inverse_entail_wit_2_split_goal_4 :=
forall (p: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  (0 < (p - (p ÷ i ) ))
.

Definition linear_modular_inverse_entail_wit_2_split_goal_5 :=
forall (p: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  ((p % ( i ) ) < i)
.

Definition linear_modular_inverse_entail_wit_2_split_goal_6 :=
forall (p: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i < p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  (1 <= (p % ( i ) ))
.

Definition linear_modular_inverse_entail_wit_3 :=
(
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 (i + 1 ) ((@app Z) (values) (((@cons Z) ((((p - quotient ) * (Znth (remainder - 1 ) values 0) ) % ( p ) )) ((@nil Z))))) )
  **  (IntArray.undef_seg inverse (i + 1 ) p )
|--
  EX (values_2: (@list Z)) ,
  “ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  “ (2 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= p) ”
  &&  “ (((@Zlength Z) (values_2)) = ((i + 1 ) - 1 )) ”
  &&  “ (ModularInversePrefix p (i + 1 ) values_2 ) ”
  &&  (IntArray.seg inverse 1 (i + 1 ) values_2 )
  **  (IntArray.undef_seg inverse (i + 1 ) p )
) \/
(
forall (p: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  TT && emp 
|--
  “ (ModularInversePrefix p (i + 1 ) ((@app Z) (values) (((@cons Z) ((((p - (p ÷ i ) ) * (Znth ((p % ( i ) ) - 1 ) values 0) ) % ( p ) )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (values) (((@cons Z) ((((p - (p ÷ i ) ) * (Znth ((p % ( i ) ) - 1 ) values 0) ) % ( p ) )) ((@nil Z))))))) = ((i + 1 ) - 1 )) ”
  &&  emp
).

Definition linear_modular_inverse_entail_wit_3_split_goal_1 :=
forall (p: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (ModularInversePrefix p (i + 1 ) ((@app Z) (values) (((@cons Z) ((((p - (p ÷ i ) ) * (Znth ((p % ( i ) ) - 1 ) values 0) ) % ( p ) )) ((@nil Z))))) )
.

Definition linear_modular_inverse_entail_wit_3_split_goal_2 :=
forall (p: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (((@Zlength Z) (((@app Z) (values) (((@cons Z) ((((p - (p ÷ i ) ) * (Znth ((p % ( i ) ) - 1 ) values 0) ) % ( p ) )) ((@nil Z))))))) = ((i + 1 ) - 1 ))
.

Definition linear_modular_inverse_return_wit_1 :=
(
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i >= p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 i values )
  **  (IntArray.undef_seg inverse i p )
|--
  EX (values_2: (@list Z)) ,
  “ (ModularInversePrefix p p values_2 ) ”
  &&  (IntArray.seg inverse 1 p values_2 )
) \/
(
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z)  (PreH1 : (i >= p)) (PreH2 : (PrimeForLinearInverse p )) (PreH3 : (2 <= p)) (PreH4 : (p <= 46340)) (PreH5 : (2 <= i)) (PreH6 : (i <= p)) (PreH7 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH8 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 i values )
|--
  EX (values_2: (@list Z)) ,
  “ (ModularInversePrefix p p values_2 ) ”
  &&  (IntArray.seg inverse 1 p values_2 )
).

Definition linear_modular_inverse_partial_solve_wit_1 :=
forall (p: Z) (inverse: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)),
  (IntArray.undef_seg inverse 1 p )
|--
  “ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  (((inverse + (1 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg inverse (1 + 1 ) p )
.

Definition linear_modular_inverse_partial_solve_wit_2 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 i values )
  **  (IntArray.undef_seg inverse i p )
|--
  “ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i < p) ”
  &&  “ (quotient = (p ÷ i )) ”
  &&  “ (remainder = (p % ( i ) )) ”
  &&  “ (1 <= remainder) ”
  &&  “ (remainder < i) ”
  &&  “ (0 < (p - quotient )) ”
  &&  “ ((p - quotient ) < p) ”
  &&  “ (0 < (Znth (remainder - 1 ) values 0)) ”
  &&  “ ((Znth (remainder - 1 ) values 0) < p) ”
  &&  “ (((@Zlength Z) (values)) = (i - 1 )) ”
  &&  “ (ModularInversePrefix p i values ) ”
  &&  (((inverse + (remainder * sizeof(INT)))) # Int  |-> (Znth (remainder - 1 ) values 0))
  **  (IntArray.missing_i inverse remainder 1 i values )
  **  (IntArray.undef_seg inverse i p )
.

Definition linear_modular_inverse_partial_solve_wit_3 :=
forall (p: Z) (inverse: Z) (values: (@list Z)) (i: Z) (quotient: Z) (remainder: Z)  (PreH1 : (PrimeForLinearInverse p )) (PreH2 : (2 <= p)) (PreH3 : (p <= 46340)) (PreH4 : (2 <= i)) (PreH5 : (i < p)) (PreH6 : (quotient = (p ÷ i ))) (PreH7 : (remainder = (p % ( i ) ))) (PreH8 : (1 <= remainder)) (PreH9 : (remainder < i)) (PreH10 : (0 < (p - quotient ))) (PreH11 : ((p - quotient ) < p)) (PreH12 : (0 < (Znth (remainder - 1 ) values 0))) (PreH13 : ((Znth (remainder - 1 ) values 0) < p)) (PreH14 : (((@Zlength Z) (values)) = (i - 1 ))) (PreH15 : (ModularInversePrefix p i values )),
  (IntArray.seg inverse 1 i values )
  **  (IntArray.undef_seg inverse i p )
|--
  “ (PrimeForLinearInverse p ) ”
  &&  “ (2 <= p) ”
  &&  “ (p <= 46340) ”
  &&  “ (2 <= i) ”
  &&  “ (i < p) ”
  &&  “ (quotient = (p ÷ i )) ”
  &&  “ (remainder = (p % ( i ) )) ”
  &&  “ (1 <= remainder) ”
  &&  “ (remainder < i) ”
  &&  “ (0 < (p - quotient )) ”
  &&  “ ((p - quotient ) < p) ”
  &&  “ (0 < (Znth (remainder - 1 ) values 0)) ”
  &&  “ ((Znth (remainder - 1 ) values 0) < p) ”
  &&  “ (((@Zlength Z) (values)) = (i - 1 )) ”
  &&  “ (ModularInversePrefix p i values ) ”
  &&  (((inverse + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg inverse (i + 1 ) p )
  **  (IntArray.seg inverse 1 i values )
.

Module Type VC_Correct.


Axiom proof_of_linear_modular_inverse_safety_wit_1 : linear_modular_inverse_safety_wit_1.
Axiom proof_of_linear_modular_inverse_safety_wit_2 : linear_modular_inverse_safety_wit_2.
Axiom proof_of_linear_modular_inverse_safety_wit_3 : linear_modular_inverse_safety_wit_3.
Axiom proof_of_linear_modular_inverse_safety_wit_4 : linear_modular_inverse_safety_wit_4.
Axiom proof_of_linear_modular_inverse_safety_wit_5 : linear_modular_inverse_safety_wit_5.
Axiom proof_of_linear_modular_inverse_safety_wit_6 : linear_modular_inverse_safety_wit_6.
Axiom proof_of_linear_modular_inverse_safety_wit_7 : linear_modular_inverse_safety_wit_7.
Axiom proof_of_linear_modular_inverse_safety_wit_8 : linear_modular_inverse_safety_wit_8.
Axiom proof_of_linear_modular_inverse_safety_wit_9 : linear_modular_inverse_safety_wit_9.
Axiom proof_of_linear_modular_inverse_safety_wit_10 : linear_modular_inverse_safety_wit_10.
Axiom proof_of_linear_modular_inverse_entail_wit_1 : linear_modular_inverse_entail_wit_1.
Axiom proof_of_linear_modular_inverse_entail_wit_2 : linear_modular_inverse_entail_wit_2.
Axiom proof_of_linear_modular_inverse_entail_wit_3 : linear_modular_inverse_entail_wit_3.
Axiom proof_of_linear_modular_inverse_return_wit_1 : linear_modular_inverse_return_wit_1.
Axiom proof_of_linear_modular_inverse_partial_solve_wit_1 : linear_modular_inverse_partial_solve_wit_1.
Axiom proof_of_linear_modular_inverse_partial_solve_wit_2 : linear_modular_inverse_partial_solve_wit_2.
Axiom proof_of_linear_modular_inverse_partial_solve_wit_3 : linear_modular_inverse_partial_solve_wit_3.

End VC_Correct.
