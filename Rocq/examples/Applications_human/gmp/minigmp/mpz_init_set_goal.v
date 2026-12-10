From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_init_set.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z x z )))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r z )
  **  (store_Z x z )))
  F.
End mpz_init_set.
Module mpz_set.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  ((store_Z rop old )
  **  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  ((store_Z rop z )
  **  (store_Z op z )))
  F.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  F.
End mpz_set.
Module mpz_init.
Definition abs : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun x (_ : unit) =>
  ((store_Z x 0 )))
  F.
End mpz_init.
End Specs.

Module FnPtrSpec.
Module mpz_init_set.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init_set" ) ) Specs.mpz_init_set.default.
End mpz_init_set.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.eq.
End mpz_set.
Module mpz_init.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End mpz_init.
End FnPtrSpec.

(*----- Function mpz_init_set -----*)

Definition mpz_init_set_return_wit_1 :=
forall (z: Z) (r: Z) (x: Z) ,
  (store_Z r z )
  **  (store_Z x z )
|--
  (store_Z r z )
  **  (store_Z x z )
.

Definition mpz_init_set_partial_solve_wit_1 :=
forall (z: Z) (r: Z) (x: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z x z )
|--
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z x z )
.

Definition mpz_init_set_partial_solve_wit_2 :=
forall (z: Z) (r: Z) (x: Z) ,
  (store_Z r 0 )
  **  (store_Z x z )
|--
  (store_Z r 0 )
  **  (store_Z x z )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_init_set_return_wit_1 : mpz_init_set_return_wit_1.
Axiom proof_of_mpz_init_set_partial_solve_wit_1 : mpz_init_set_partial_solve_wit_1.
Axiom proof_of_mpz_init_set_partial_solve_wit_2 : mpz_init_set_partial_solve_wit_2.

End VC_Correct.
