From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_ui_sub.
Definition r_eq_b : naive_C_Rules.Spec ([ * struct "__mpz_struct"; u32;  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (zb: Z),
ALL (a0: Z),
HoareFun ([ * struct "__mpz_struct"; u32;  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as a), (_ as b))) =>
  (“ (r = b) ”
  &&  “ (a = a0) ”
  &&  “ (0 <= a0) ”
  &&  (store_Z b zb )))
  (fun '((_ as r), ((_ as a), (_ as b))) (_ : unit) =>
  ((store_Z b (a0 - zb ) )))
  F.
End mpz_ui_sub.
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
Module mpz_neg.
Definition eq : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (z: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as rop), (_ as op)) =>
  (“ (rop = op) ”
  &&  (store_Z op z )))
  (fun '((_ as rop), (_ as op)) (_ : unit) =>
  (“ (rop = op) ”
  &&  (store_Z op (-z) )))
  F.
End mpz_neg.
End Specs.

Module FnPtrSpec.
Module mpz_ui_sub.
Definition r_eq_b : Assertion :=
  func_ptr_spec ( &( "mpz_ui_sub" ) ) Specs.mpz_ui_sub.r_eq_b.
End mpz_ui_sub.
Module mpz_add_ui.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add_ui" ) ) Specs.mpz_add_ui.r_eq_a.
End mpz_add_ui.
Module mpz_neg.
Definition eq : Assertion :=
  func_ptr_spec ( &( "mpz_neg" ) ) Specs.mpz_neg.eq.
End mpz_neg.
End FnPtrSpec.

(*----- Function mpz_ui_sub -----*)

Definition mpz_ui_sub_return_wit_1 :=
(
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (r = b)) (PreH3 : (a = a0)) (PreH4 : (0 <= a0)),
  (store_Z r ((-zb) + a0 ) )
|--
  (store_Z b (a0 - zb ) )
) \/
(
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (r = b)) (PreH3 : (a = a0)) (PreH4 : (0 <= a0)),
  (store_Z r ((-zb) + a0 ) )
|--
  (store_Z b (a0 - zb ) )
).

Definition mpz_ui_sub_return_wit_1_split_goal_spatial :=
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (r = b)) (PreH3 : (a = a0)) (PreH4 : (0 <= a0)),
  (store_Z r ((-zb) + a0 ) )
|--
  (store_Z b (a0 - zb ) )
.

Definition mpz_ui_sub_partial_solve_wit_1 :=
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (a = a0)) (PreH3 : (0 <= a0)),
  (store_Z b zb )
|--
  “ (r = b) ”
  &&  “ (r = b) ”
  &&  “ (a = a0) ”
  &&  “ (0 <= a0) ”
  &&  (store_Z b zb )
.

Definition mpz_ui_sub_partial_solve_wit_2 :=
forall (zb: Z) (a0: Z) (r: Z) (a: Z) (b: Z)  (PreH1 : (r = b)) (PreH2 : (r = b)) (PreH3 : (a = a0)) (PreH4 : (0 <= a0)),
  (store_Z b (-zb) )
|--
  “ (r = r) ”
  &&  “ (a = a0) ”
  &&  “ (0 <= a0) ”
  &&  “ (r = b) ”
  &&  “ (r = b) ”
  &&  “ (a = a0) ”
  &&  “ (0 <= a0) ”
  &&  (store_Z r (-zb) )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_ui_sub_return_wit_1 : mpz_ui_sub_return_wit_1.
Axiom proof_of_mpz_ui_sub_partial_solve_wit_1 : mpz_ui_sub_partial_solve_wit_1.
Axiom proof_of_mpz_ui_sub_partial_solve_wit_2 : mpz_ui_sub_partial_solve_wit_2.

End VC_Correct.
