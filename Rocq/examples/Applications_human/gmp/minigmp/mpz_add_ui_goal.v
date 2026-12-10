From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_add_ui.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u32], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (b0: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"; u32], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za + b0 ) )))
  F.
End mpz_add_ui.
Module mpz_add.
Definition r_eq_a : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (za: Z),
ALL (zb: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = a) ”
  &&  (store_Z a za )
  **  (store_Z b zb )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z a (za + zb ) )
  **  (store_Z b zb )))
  F.
End mpz_add.
Module mpz_clear.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun r =>
  ((store_Z r n )))
  (fun r (_ : unit) =>
  (EX (size: Z)  (cap: Z)  (ptr: Z) ,
  ((&((r)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((r)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  F.
End mpz_clear.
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
Module free_mpz_struct.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (size: Z),
ALL (cap: Z),
ALL (ptr: Z),
HoareFun ([ * struct "__mpz_struct"], void)%ctype
  (fun x =>
  (((&((x)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((x)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)))
  (fun x (_ : unit) =>
  (TT && emp ))
  F.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : naive_C_Rules.Spec ([],  * struct "__mpz_struct")%ctype :=
  fun F =>
HoareFun ([],  * struct "__mpz_struct")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)))
  F.
End malloc_mpz_struct.
End Specs.

Module FnPtrSpec.
Module mpz_add_ui.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add_ui" ) ) Specs.mpz_add_ui.r_eq_a.
End mpz_add_ui.
Module mpz_add.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add" ) ) Specs.mpz_add.r_eq_a.
End mpz_add.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module mpz_init_set_ui.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_init_set_ui" ) ) Specs.mpz_init_set_ui.default.
End mpz_init_set_ui.
Module free_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End malloc_mpz_struct.
End FnPtrSpec.

(*----- Function mpz_add_ui -----*)

Definition mpz_add_ui_return_wit_1 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  (store_Z a (za + b0 ) )
|--
  (store_Z a (za + b0 ) )
.

Definition mpz_add_ui_partial_solve_wit_1 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = a)) (PreH2 : (b = b0)) (PreH3 : (0 <= b0)),
  (store_Z a za )
|--
  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )
.

Definition mpz_add_ui_partial_solve_wit_2 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a za )
|--
  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  “ (retval <> 0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z a za )
.

Definition mpz_add_ui_partial_solve_wit_3 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  (store_Z retval b0 )
  **  (store_Z a za )
|--
  “ (r = a) ”
  &&  “ (retval <> 0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z a za )
  **  (store_Z retval b0 )
.

Definition mpz_add_ui_partial_solve_wit_4 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  (store_Z a (za + b0 ) )
  **  (store_Z retval b0 )
|--
  “ (retval <> 0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  (store_Z retval b0 )
  **  (store_Z a (za + b0 ) )
.

Definition mpz_add_ui_partial_solve_wit_5 :=
forall (za: Z) (b0: Z) (r: Z) (a: Z) (b: Z) (retval: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (retval <> 0)) (PreH2 : (r = a)) (PreH3 : (b = b0)) (PreH4 : (0 <= b0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a (za + b0 ) )
|--
  “ (retval <> 0) ”
  &&  “ (r = a) ”
  &&  “ (b = b0) ”
  &&  “ (0 <= b0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z a (za + b0 ) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_add_ui_return_wit_1 : mpz_add_ui_return_wit_1.
Axiom proof_of_mpz_add_ui_partial_solve_wit_1 : mpz_add_ui_partial_solve_wit_1.
Axiom proof_of_mpz_add_ui_partial_solve_wit_2 : mpz_add_ui_partial_solve_wit_2.
Axiom proof_of_mpz_add_ui_partial_solve_wit_3 : mpz_add_ui_partial_solve_wit_3.
Axiom proof_of_mpz_add_ui_partial_solve_wit_4 : mpz_add_ui_partial_solve_wit_4.
Axiom proof_of_mpz_add_ui_partial_solve_wit_5 : mpz_add_ui_partial_solve_wit_5.

End VC_Correct.
