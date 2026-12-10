From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_addmul.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z1: Z),
ALL (z2: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), ((_ as op1), (_ as op2))) =>
  ((store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  (fun '((_ as rop), ((_ as op1), (_ as op2))) (_ : unit) =>
  ((store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  F.
End mpz_addmul.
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
Module mpz_mul.
Definition neq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (z1: Z),
ALL (z2: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), ((_ as op1), (_ as op2))) =>
  ((store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  (fun '((_ as rop), ((_ as op1), (_ as op2))) (_ : unit) =>
  ((store_Z rop (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )))
  F.
End mpz_mul.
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
Module mpz_addmul.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_addmul" ) ) Specs.mpz_addmul.default.
End mpz_addmul.
Module mpz_add.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add" ) ) Specs.mpz_add.r_eq_a.
End mpz_add.
Module mpz_mul.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_mul" ) ) Specs.mpz_mul.neq.
End mpz_mul.
Module mpz_clear.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_clear" ) ) Specs.mpz_clear.default.
End mpz_clear.
Module mpz_init.
Definition abs : Assertion :=
  func_ptr_spec ( &( "mpz_init" ) ) Specs.mpz_init.abs.
End mpz_init.
Module free_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_mpz_struct" ) ) Specs.free_mpz_struct.default.
End free_mpz_struct.
Module malloc_mpz_struct.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mpz_struct" ) ) Specs.malloc_mpz_struct.default.
End malloc_mpz_struct.
End FnPtrSpec.

(*----- Function mpz_addmul -----*)

Definition mpz_addmul_return_wit_1 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_1 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) ,
  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_2 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  “ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_)
  **  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_3 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (store_Z retval 0 )
  **  (store_Z rop old )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  “ (retval <> 0) ”
  &&  (store_Z retval 0 )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
  **  (store_Z rop old )
.

Definition mpz_addmul_partial_solve_wit_4 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (store_Z retval (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
  **  (store_Z rop old )
|--
  “ (rop = rop) ”
  &&  “ (retval <> 0) ”
  &&  (store_Z rop old )
  **  (store_Z retval (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_5 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z)  (PreH1 : (retval <> 0)),
  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z retval (z1 * z2 ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  “ (retval <> 0) ”
  &&  (store_Z retval (z1 * z2 ) )
  **  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Definition mpz_addmul_partial_solve_wit_6 :=
forall (old: Z) (z1: Z) (z2: Z) (rop: Z) (op1: Z) (op2: Z) (retval: Z) (size: Z) (cap: Z) (ptr: Z)  (PreH1 : (retval <> 0)),
  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
|--
  “ (retval <> 0) ”
  &&  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> size)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> cap)
  **  ((&((retval)  # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> ptr)
  **  (store_Z rop (old + (z1 * z2 ) ) )
  **  (store_Z op1 z1 )
  **  (store_Z op2 z2 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_addmul_return_wit_1 : mpz_addmul_return_wit_1.
Axiom proof_of_mpz_addmul_partial_solve_wit_1 : mpz_addmul_partial_solve_wit_1.
Axiom proof_of_mpz_addmul_partial_solve_wit_2 : mpz_addmul_partial_solve_wit_2.
Axiom proof_of_mpz_addmul_partial_solve_wit_3 : mpz_addmul_partial_solve_wit_3.
Axiom proof_of_mpz_addmul_partial_solve_wit_4 : mpz_addmul_partial_solve_wit_4.
Axiom proof_of_mpz_addmul_partial_solve_wit_5 : mpz_addmul_partial_solve_wit_5.
Axiom proof_of_mpz_addmul_partial_solve_wit_6 : mpz_addmul_partial_solve_wit_6.

End VC_Correct.
