From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_init_set_ui.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (x0: Z),
HoareFun ([ * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (“ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r x0 )))
  F.
End mpz_init_set_ui.
Module mpz_set_ui.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (x0: Z),
HoareFun ([ * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as r), (_ as x)) =>
  (“ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  (store_Z r old )))
  (fun '((_ as r), (_ as x)) (_ : unit) =>
  ((store_Z r x0 )))
  F.
End mpz_set_ui.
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
Module mpz_init_set_ui.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init_set_ui" ) ) Specs.mpz_init_set_ui.default.
End mpz_init_set_ui.
Module mpz_set_ui.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_set_ui" ) ) Specs.mpz_set_ui.default.
End mpz_set_ui.
Module mpz_init.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End mpz_init.
End FnPtrSpec.

(*----- Function mpz_init_set_ui -----*)

Definition mpz_init_set_ui_return_wit_1 :=
forall (x0: Z) (r: Z) (x: Z)  (PreH1 : (x = x0)) (PreH2 : (0 <= x0)),
  (store_Z r x0 )
|--
  (store_Z r x0 )
.

Definition mpz_init_set_ui_partial_solve_wit_1 :=
forall (x0: Z) (r: Z) (x: Z)  (PreH1 : (x = x0)) (PreH2 : (0 <= x0)),
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
|--
  “ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
.

Definition mpz_init_set_ui_partial_solve_wit_2 :=
forall (x0: Z) (r: Z) (x: Z)  (PreH1 : (x = x0)) (PreH2 : (0 <= x0)),
  (store_Z r 0 )
|--
  “ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  “ (x = x0) ”
  &&  “ (0 <= x0) ”
  &&  (store_Z r 0 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_init_set_ui_return_wit_1 : mpz_init_set_ui_return_wit_1.
Axiom proof_of_mpz_init_set_ui_partial_solve_wit_1 : mpz_init_set_ui_partial_solve_wit_1.
Axiom proof_of_mpz_init_set_ui_partial_solve_wit_2 : mpz_init_set_ui_partial_solve_wit_2.

End VC_Correct.
