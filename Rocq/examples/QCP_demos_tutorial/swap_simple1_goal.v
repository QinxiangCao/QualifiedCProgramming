From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.swap_simple1_lib.
Local Open Scope sac.

Module Specs.
Module swap_int_pair.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  ((store_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_int_pair p y x )))
  F.
End swap_int_pair.
End Specs.

Module FnPtrSpec.
Module swap_int_pair.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_int_pair" ) ) Specs.swap_int_pair.default.
End swap_int_pair.
End FnPtrSpec.

(*----- Function swap_int_pair -----*)

Definition swap_int_pair_entail_wit_1 :=
(
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
) \/
(
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
).

Definition swap_int_pair_entail_wit_1_split_goal_spatial :=
forall (x: Z) (y: Z) (p: Z) ,
  (store_int_pair p x y )
|--
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> x)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> y)
.

Definition swap_int_pair_return_wit_1 :=
(
forall (x: Z) (y: Z) (p: Z) ,
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> y)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> x)
|--
  (store_int_pair p y x )
) \/
(
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (y >= INT_MIN)),
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> y)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> x)
|--
  (store_int_pair p y x )
).

Definition swap_int_pair_return_wit_1_split_goal_spatial :=
forall (x: Z) (y: Z) (p: Z)  (PreH1 : (x <= INT_MAX)) (PreH2 : (y <= INT_MAX)) (PreH3 : (x >= INT_MIN)) (PreH4 : (y >= INT_MIN)),
  ((&((p)  # "int_pair" ->ₛ "a")) # Int  |-> y)
  **  ((&((p)  # "int_pair" ->ₛ "b")) # Int  |-> x)
|--
  (store_int_pair p y x )
.

Module Type VC_Correct.


Axiom proof_of_swap_int_pair_entail_wit_1 : swap_int_pair_entail_wit_1.
Axiom proof_of_swap_int_pair_return_wit_1 : swap_int_pair_return_wit_1.

End VC_Correct.
