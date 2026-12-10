From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.

Module Specs.
Module mpz_tdiv_r.
Definition r_eq_n_read0 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as n), (_ as d))) =>
  (“ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )))
  (fun '((_ as r), ((_ as n), (_ as d))) (_ : unit) =>
  (EX (qv: Z)  (rv: Z) ,
  “ (r = n) ”
  &&  “ (mpz_div_qr_math 2 zn zd qv rv ) ”
  &&  (store_Z_read0 n rv )
  **  (store_Z d zd )))
  F.
Definition r_eq_n : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as n), (_ as d))) =>
  (“ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )))
  (fun '((_ as r), ((_ as n), (_ as d))) (_ : unit) =>
(orp
  (EX (qv: Z)  (rv: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv * zd ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zd))) ”
  &&  “ (rv = 0) ”
  &&  (store_Z n rv )
  **  (store_Z d zd ))
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (same_sign rv_2 zn ) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd ))))
  F.
End mpz_tdiv_r.
Module mpz_div_qr.
Definition r_eq_n_read0 : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (r0 = n0) ”
  &&  “ (n0 <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (r0 = n0) ”
  &&  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z_read0 n0 rv )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )))
  F.
Definition r_eq_n : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype :=
  fun F =>
ALL (q0: Z),
ALL (r0: Z),
ALL (n0: Z),
ALL (d0: Z),
ALL (mode0: Z),
ALL (old_q: Z),
ALL (zn: Z),
ALL (zd: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"; i32], i32)%ctype
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) =>
  (“ (q = q0) ”
  &&  “ (r = r0) ”
  &&  “ (n = n0) ”
  &&  “ (d = d0) ”
  &&  “ (mode = mode0) ”
  &&  “ (r0 = n0) ”
  &&  “ (n0 <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (mode0 = 2) ”
  &&  (store_Z n0 zn )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 old_q )))
  (fun '((_ as q), ((_ as r), ((_ as n), ((_ as d), (_ as mode))))) retval =>
  (EX (qv: Z)  (rv: Z) ,
  “ (r0 = n0) ”
  &&  “ (mpz_div_qr_math mode0 zn zd qv rv ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (mpz_div_qr_ret_ok retval rv ) ”
  &&  (store_Z n0 rv )
  **  (store_Z d0 zd )
  **  (optional_store_Z q0 qv )))
  F.
End mpz_div_qr.
End Specs.

Module FnPtrSpec.
Module mpz_tdiv_r.
Definition r_eq_n_read0 : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_r" ) ) Specs.mpz_tdiv_r.r_eq_n_read0.
Definition r_eq_n : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_r" ) ) Specs.mpz_tdiv_r.r_eq_n.
End mpz_tdiv_r.
Module mpz_div_qr.
Definition r_eq_n_read0 : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.r_eq_n_read0.
Definition r_eq_n : Assertion :=
  func_ptr_spec ( &( "mpz_div_qr" ) ) Specs.mpz_div_qr.r_eq_n.
End mpz_div_qr.
End FnPtrSpec.

(*----- Function mpz_tdiv_r -----*)

Definition mpz_tdiv_r_safety_wit_1_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_tdiv_r_safety_wit_2_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpz_tdiv_r_safety_wit_3_r_eq_n_read0 :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mpz_tdiv_r_safety_wit_4_r_eq_n_read0 :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  ((( &( "d" ) )) # Ptr  |-> d)
  **  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition mpz_tdiv_r_entail_wit_1_r_eq_n :=
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
) \/
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
).

Definition mpz_tdiv_r_entail_wit_1_r_eq_n_split_goal_spatial :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
.

Definition mpz_tdiv_r_entail_wit_2_r_eq_n_read0 :=
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
) \/
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
).

Definition mpz_tdiv_r_entail_wit_2_r_eq_n_read0_split_goal_spatial :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
|--
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
.

Definition mpz_tdiv_r_entail_wit_3_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : (mpz_div_qr_ret_ok retval rv )) (PreH6 : (r = n)) (PreH7 : (n <> 0)) (PreH8 : (zd <> 0)),
  (store_Z n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (rv_2 = 0) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv_2 ))
  ||
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (same_sign rv_2 zn ) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv_2 ))
.

Definition mpz_tdiv_r_entail_wit_4_r_eq_n_read0 :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (retval: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (mpz_div_qr_math 2 zn zd qv rv )) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : (mpz_div_qr_ret_ok retval rv )) (PreH6 : (r = n)) (PreH7 : (n <> 0)) (PreH8 : (zn <> 0)) (PreH9 : (zd <> 0)),
  (store_Z_read0 n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zn <> 0) ”
  &&  “ (mpz_div_qr_math 2 zn zd qv_2 rv_2 ) ”
  &&  (store_Z_read0 n rv_2 )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv_2 )
.

Definition mpz_tdiv_r_return_wit_1_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((qv * zd ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs (zd)))) (PreH5 : (rv = 0)),
  (store_Z n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (rv_2 = 0) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd ))
  ||
  (EX (qv_3: Z)  (rv_3: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_3 * zd ) + rv_3 )) ”
  &&  “ ((Zabs (rv_3)) < (Zabs (zd))) ”
  &&  “ (same_sign rv_3 zn ) ”
  &&  (store_Z n rv_3 )
  **  (store_Z d zd ))
.

Definition mpz_tdiv_r_return_wit_2_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zd <> 0)) (PreH3 : (zn = ((qv * zd ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs (zd)))) (PreH5 : (same_sign rv zn )),
  (store_Z n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_2 * zd ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zd))) ”
  &&  “ (rv_2 = 0) ”
  &&  (store_Z n rv_2 )
  **  (store_Z d zd ))
  ||
  (EX (qv_3: Z)  (rv_3: Z) ,
  “ (r = n) ”
  &&  “ (zd <> 0) ”
  &&  “ (zn = ((qv_3 * zd ) + rv_3 )) ”
  &&  “ ((Zabs (rv_3)) < (Zabs (zd))) ”
  &&  “ (same_sign rv_3 zn ) ”
  &&  (store_Z n rv_3 )
  **  (store_Z d zd ))
.

Definition mpz_tdiv_r_return_wit_3_r_eq_n_read0 :=
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zn <> 0)) (PreH3 : (mpz_div_qr_math 2 zn zd qv rv )),
  (store_Z_read0 n rv )
  **  (store_Z d zd )
  **  (optional_store_Z 0 qv )
|--
  EX (qv_2: Z)  (rv_2: Z) ,
  “ (r = n) ”
  &&  “ (mpz_div_qr_math 2 zn zd qv_2 rv_2 ) ”
  &&  (store_Z_read0 n rv_2 )
  **  (store_Z d zd )
) \/
(
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zn <> 0)) (PreH3 : (mpz_div_qr_math 2 zn zd qv rv )),
  (optional_store_Z 0 qv )
|--
  TT && emp 
).

Definition mpz_tdiv_r_return_wit_3_r_eq_n_read0_split_goal_spatial :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (qv: Z) (rv: Z)  (PreH1 : (r = n)) (PreH2 : (zn <> 0)) (PreH3 : (mpz_div_qr_math 2 zn zd qv rv )),
  (optional_store_Z 0 qv )
|--
  TT && emp 
.

Definition mpz_tdiv_r_partial_solve_wit_1_r_eq_n :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (0 = 0) ”
  &&  “ (r = r) ”
  &&  “ (n = n) ”
  &&  “ (d = d) ”
  &&  “ (2 = 2) ”
  &&  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (2 = 2) ”
  &&  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
.

Definition mpz_tdiv_r_partial_solve_wit_2_r_eq_n_read0 :=
forall (zn: Z) (zd: Z) (r: Z) (n: Z) (d: Z)  (PreH1 : (r = n)) (PreH2 : (n <> 0)) (PreH3 : (zn <> 0)) (PreH4 : (zd <> 0)),
  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
|--
  “ (0 = 0) ”
  &&  “ (r = r) ”
  &&  “ (n = n) ”
  &&  “ (d = d) ”
  &&  “ (2 = 2) ”
  &&  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  “ (2 = 2) ”
  &&  “ (r = n) ”
  &&  “ (n <> 0) ”
  &&  “ (zn <> 0) ”
  &&  “ (zd <> 0) ”
  &&  (store_Z n zn )
  **  (store_Z d zd )
  **  (optional_store_Z 0 0 )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.

Axiom proof_of_mpz_tdiv_r_safety_wit_1_r_eq_n : mpz_tdiv_r_safety_wit_1_r_eq_n.
Axiom proof_of_mpz_tdiv_r_safety_wit_2_r_eq_n : mpz_tdiv_r_safety_wit_2_r_eq_n.
Axiom proof_of_mpz_tdiv_r_safety_wit_3_r_eq_n_read0 : mpz_tdiv_r_safety_wit_3_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_safety_wit_4_r_eq_n_read0 : mpz_tdiv_r_safety_wit_4_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_entail_wit_1_r_eq_n : mpz_tdiv_r_entail_wit_1_r_eq_n.
Axiom proof_of_mpz_tdiv_r_entail_wit_2_r_eq_n_read0 : mpz_tdiv_r_entail_wit_2_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_entail_wit_3_r_eq_n : mpz_tdiv_r_entail_wit_3_r_eq_n.
Axiom proof_of_mpz_tdiv_r_entail_wit_4_r_eq_n_read0 : mpz_tdiv_r_entail_wit_4_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_return_wit_1_r_eq_n : mpz_tdiv_r_return_wit_1_r_eq_n.
Axiom proof_of_mpz_tdiv_r_return_wit_2_r_eq_n : mpz_tdiv_r_return_wit_2_r_eq_n.
Axiom proof_of_mpz_tdiv_r_return_wit_3_r_eq_n_read0 : mpz_tdiv_r_return_wit_3_r_eq_n_read0.
Axiom proof_of_mpz_tdiv_r_partial_solve_wit_1_r_eq_n : mpz_tdiv_r_partial_solve_wit_1_r_eq_n.
Axiom proof_of_mpz_tdiv_r_partial_solve_wit_2_r_eq_n_read0 : mpz_tdiv_r_partial_solve_wit_2_r_eq_n_read0.

End VC_Correct.
