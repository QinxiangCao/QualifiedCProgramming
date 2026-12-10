From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_divexact.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as q), ((_ as num), (_ as den))) =>
  (“ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )))
  (fun '((_ as q), ((_ as num), (_ as den))) (_ : unit) =>
  ((store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )))
  F.
End mpz_divexact.
Module mpz_div_qr.
Definition nonalias : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (old_r: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )
  **  (optional_store_Z r0 old_r )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )
  **  (optional_store_Z r0 rv )))
  F.
End mpz_div_qr.
End Specs.

Module FnPtrSpec.
Module mpz_divexact.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_divexact" ) ) Specs.mpz_divexact.default.
End mpz_divexact.
Module mpz_div_qr.
Definition nonalias : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.nonalias.
End mpz_div_qr.
End FnPtrSpec.

(*----- Function mpz_divexact -----*)

Definition mpz_divexact_safety_wit_1 :=
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "num" ) )) # Ptr  |-> num)
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_divexact_safety_wit_2 :=
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  ((( &( "q" ) )) # Ptr  |-> q)
  **  ((( &( "num" ) )) # Ptr  |-> num)
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpz_divexact_entail_wit_1 :=
(
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
|--
  “ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
) \/
(
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
|--
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 0 )
).

Definition mpz_divexact_entail_wit_1_split_goal_spatial :=
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
|--
  (store_Z q old )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 0 )
.

Definition mpz_divexact_entail_wit_2 :=
(
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval rv )) (PreH5 : (q <> 0)) (PreH6 : (zd <> 0)) (PreH7 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q qv )
  **  (optional_store_Z 0 rv )
|--
  EX (qv_2: Z)  (rv_2: Z) ,
  “ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  “ (qv_2 = (zn ÷ zd )) ”
  &&  “ (rv_2 = 0) ”
  &&  “ (mpz_div_qr_math 2 zn zd qv_2 rv_2 ) ”
  &&  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q qv_2 )
  **  (optional_store_Z 0 rv_2 )
) \/
(
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval rv )) (PreH5 : (q <> 0)) (PreH6 : (zd <> 0)) (PreH7 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q qv )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 rv )
|--
  “ (mpz_div_qr_math 2 zn zd (zn ÷ zd ) 0 ) ”
  &&  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q (zn ÷ zd ) )
  **  (optional_store_Z 0 0 )
).

Definition mpz_divexact_entail_wit_2_split_goal_1 :=
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval rv )) (PreH5 : (q <> 0)) (PreH6 : (zd <> 0)) (PreH7 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q qv )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 rv )
|--
  “ (mpz_div_qr_math 2 zn zd (zn ÷ zd ) 0 ) ”
.

Definition mpz_divexact_entail_wit_2_split_goal_spatial :=
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (mpz_div_qr_ret_ok retval rv )) (PreH5 : (q <> 0)) (PreH6 : (zd <> 0)) (PreH7 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z q qv )
  **  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z 0 rv )
|--
  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q (zn ÷ zd ) )
  **  (optional_store_Z 0 0 )
.

Definition mpz_divexact_return_wit_1 :=
(
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (qv: Z) (rv: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))) (PreH4 : (qv = (zn ÷ zd ))) (PreH5 : (rv = 0)) (PreH6 : (mpz_div_qr_math 2 zn zd qv rv )),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q qv )
  **  (optional_store_Z 0 rv )
|--
  (store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )
) \/
(
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (qv: Z) (rv: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))) (PreH4 : (qv = (zn ÷ zd ))) (PreH5 : (rv = 0)) (PreH6 : (mpz_div_qr_math 2 zn zd qv rv )),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q qv )
  **  (optional_store_Z 0 rv )
|--
  (store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )
).

Definition mpz_divexact_return_wit_1_split_goal_spatial :=
forall (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z) (qv: Z) (rv: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))) (PreH4 : (qv = (zn ÷ zd ))) (PreH5 : (rv = 0)) (PreH6 : (mpz_div_qr_math 2 zn zd qv rv )),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (store_Z q qv )
  **  (optional_store_Z 0 rv )
|--
  (store_Z q (zn ÷ zd ) )
  **  (store_Z num zn )
  **  (store_Z den zd )
.

Definition mpz_divexact_partial_solve_wit_1 :=
forall (old: Z) (zn: Z) (zd: Z) (q: Z) (num: Z) (den: Z)  (PreH1 : (q <> 0)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((zn ÷ zd ) * zd ))),
  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
|--
  “ (q = q) ”
  &&  “ (0 = 0) ”
  &&  “ (num = num) ”
  &&  “ (den = den) ”
  &&  “ (2 = 2) ”
  &&  “ (zd <> 0) ”
  &&  “ (2 = 2) ”
  &&  “ (q <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((zn ÷ zd ) * zd )) ”
  &&  (store_Z num zn )
  **  (store_Z den zd )
  **  (optional_store_Z q old )
  **  (optional_store_Z 0 0 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_divexact_safety_wit_1 : mpz_divexact_safety_wit_1.
Axiom proof_of_mpz_divexact_safety_wit_2 : mpz_divexact_safety_wit_2.
Axiom proof_of_mpz_divexact_entail_wit_1 : mpz_divexact_entail_wit_1.
Axiom proof_of_mpz_divexact_entail_wit_2 : mpz_divexact_entail_wit_2.
Axiom proof_of_mpz_divexact_return_wit_1 : mpz_divexact_return_wit_1.
Axiom proof_of_mpz_divexact_partial_solve_wit_1 : mpz_divexact_partial_solve_wit_1.

End VC_Correct.
