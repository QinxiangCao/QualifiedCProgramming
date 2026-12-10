From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_strategy_proof.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_optional_strategy_proof.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import ge_gmp_array_strategy_proof.

Module Specs.
Module mod_norm_gmp.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype :=
  fun F =>
ALL (old: Z),
ALL (zx: Z),
ALL (zp: Z),
HoareFun ([ * struct "__mpz_struct";  * struct "__mpz_struct";  * struct "__mpz_struct"], void)%ctype
  (fun '((_ as r), ((_ as x), (_ as p))) =>
  (“ (r <> 0) ”
  &&  “ (zp > 0) ”
  &&  (store_Z r old )
  **  (store_Z x zx )
  **  (store_Z p zp )))
  (fun '((_ as r), ((_ as x), (_ as p))) (_ : unit) =>
  (EX (out: Z) ,
  “ (mod_norm_spec zp zx out ) ”
  &&  (store_Z r out )
  **  (store_Z x zx )
  **  (store_Z p zp )))
  F.
End mod_norm_gmp.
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
Module mpz_sgn.
Definition default : naive_C_Rules.Spec ([ * struct "__mpz_struct"], i32)%ctype :=
  fun F =>
ALL (n: Z),
HoareFun ([ * struct "__mpz_struct"], i32)%ctype
  (fun u =>
  ((store_Z u n )))
  (fun u retval =>
(orp
  (“ (n < 0) ”
  &&  “ (retval = (-1)) ”
  &&  (store_Z u n ))
(orp
  (“ (n = 0) ”
  &&  “ (retval = 0) ”
  &&  (store_Z u n ))
  (“ (n > 0) ”
  &&  “ (retval = 1) ”
  &&  (store_Z u n )))))
  F.
End mpz_sgn.
Module mpz_tdiv_r.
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
End mpz_set.
End Specs.

Module FnPtrSpec.
Module mod_norm_gmp.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "mod_norm_gmp" ) ) Specs.mod_norm_gmp.low_level_spec.
End mod_norm_gmp.
Module mpz_add.
Definition r_eq_a : Assertion :=
  func_ptr_spec ( &( "mpz_add" ) ) Specs.mpz_add.r_eq_a.
End mpz_add.
Module mpz_sgn.
Definition default : Assertion :=
  func_ptr_spec ( &( "mpz_sgn" ) ) Specs.mpz_sgn.default.
End mpz_sgn.
Module mpz_tdiv_r.
Definition r_eq_n : Assertion :=
  func_ptr_spec ( &( "mpz_tdiv_r" ) ) Specs.mpz_tdiv_r.r_eq_n.
End mpz_tdiv_r.
Module mpz_set.
Definition neq : Assertion :=
  func_ptr_spec ( &( "mpz_set" ) ) Specs.mpz_set.neq.
End mpz_set.
End FnPtrSpec.

(*----- Function mod_norm_gmp -----*)

Definition mod_norm_gmp_safety_wit_1 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (rv < 0)) (PreH2 : (retval = (-1))) (PreH3 : (zp > 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (rv = 0)),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |->_)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ False ”
.

Definition mod_norm_gmp_safety_wit_2 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (rv > 0)) (PreH2 : (retval = 1)) (PreH3 : (zp > 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (rv = 0)),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |->_)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ False ”
.

Definition mod_norm_gmp_safety_wit_3 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (rv = 0)) (PreH2 : (retval = 0)) (PreH3 : (zp > 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (rv = 0)),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |-> retval)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mod_norm_gmp_safety_wit_4 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (rv < 0)) (PreH2 : (retval = (-1))) (PreH3 : (zp > 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (same_sign rv zx )),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |-> retval)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mod_norm_gmp_safety_wit_5 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (rv = 0)) (PreH2 : (retval = 0)) (PreH3 : (zp > 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (same_sign rv zx )),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |-> retval)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mod_norm_gmp_safety_wit_6 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (rv > 0)) (PreH2 : (retval = 1)) (PreH3 : (zp > 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (same_sign rv zx )),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |-> retval)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition mod_norm_gmp_safety_wit_7 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (rv = 0)) (PreH3 : (retval = 0)) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (rv = 0)),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |-> retval)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ False ”
.

Definition mod_norm_gmp_safety_wit_8 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (rv < 0)) (PreH3 : (retval = (-1))) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (same_sign rv zx )),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |-> retval)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ False ”
.

Definition mod_norm_gmp_safety_wit_9 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (rv = 0)) (PreH3 : (retval = 0)) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (same_sign rv zx )),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |-> retval)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ False ”
.

Definition mod_norm_gmp_safety_wit_10 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (rv > 0)) (PreH3 : (retval = 1)) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (same_sign rv zx )),
  (store_Z r rv )
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "s" ) )) # Int  |-> retval)
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ False ”
.

Definition mod_norm_gmp_safety_wit_11 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (s: Z)  (PreH1 : (s = (-1))) (PreH2 : (zp > 0)) (PreH3 : (rv < 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (rv = 0)),
  (store_Z r (rv + zp ) )
  **  (store_Z p zp )
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (store_Z x zx )
|--
  “ False ”
.

Definition mod_norm_gmp_entail_wit_1_1 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z)  (PreH1 : (r = r)) (PreH2 : (zp <> 0)) (PreH3 : (zx = ((qv * zp ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs (zp)))) (PreH5 : (rv = 0)) (PreH6 : (r <> 0)) (PreH7 : (zp > 0)),
  (store_Z r rv )
  **  (store_Z p zp )
  **  (store_Z x zx )
|--
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (zp > 0) ”
  &&  “ (zx = ((qv_2 * zp ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zp))) ”
  &&  “ (rv_2 = 0) ”
  &&  (store_Z r rv_2 )
  **  (store_Z x zx )
  **  (store_Z p zp ))
  ||
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (zp > 0) ”
  &&  “ (zx = ((qv_2 * zp ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zp))) ”
  &&  “ (same_sign rv_2 zx ) ”
  &&  (store_Z r rv_2 )
  **  (store_Z x zx )
  **  (store_Z p zp ))
.

Definition mod_norm_gmp_entail_wit_1_2 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z)  (PreH1 : (r = r)) (PreH2 : (zp <> 0)) (PreH3 : (zx = ((qv * zp ) + rv ))) (PreH4 : ((Zabs (rv)) < (Zabs (zp)))) (PreH5 : (same_sign rv zx )) (PreH6 : (r <> 0)) (PreH7 : (zp > 0)),
  (store_Z r rv )
  **  (store_Z p zp )
  **  (store_Z x zx )
|--
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (zp > 0) ”
  &&  “ (zx = ((qv_2 * zp ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zp))) ”
  &&  “ (rv_2 = 0) ”
  &&  (store_Z r rv_2 )
  **  (store_Z x zx )
  **  (store_Z p zp ))
  ||
  (EX (qv_2: Z)  (rv_2: Z) ,
  “ (zp > 0) ”
  &&  “ (zx = ((qv_2 * zp ) + rv_2 )) ”
  &&  “ ((Zabs (rv_2)) < (Zabs (zp))) ”
  &&  “ (same_sign rv_2 zx ) ”
  &&  (store_Z r rv_2 )
  **  (store_Z x zx )
  **  (store_Z p zp ))
.

Definition mod_norm_gmp_entail_wit_2 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval < 0)) (PreH2 : (rv < 0)) (PreH3 : (retval = (-1))) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (same_sign rv zx )),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (retval = (-1)) ”
  &&  “ (zp > 0) ”
  &&  “ (rv < 0) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (same_sign rv zx ) ”
  &&  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
.

Definition mod_norm_gmp_entail_wit_3 :=
(
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (s: Z)  (PreH1 : (s = (-1))) (PreH2 : (zp > 0)) (PreH3 : (rv < 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (same_sign rv zx )),
  (store_Z r (rv + zp ) )
  **  (store_Z p zp )
  **  (store_Z x zx )
|--
  “ (s = (-1)) ”
  &&  “ (zp > 0) ”
  &&  “ (mod_norm_spec zp zx (rv + zp ) ) ”
  &&  (store_Z r (rv + zp ) )
  **  (store_Z x zx )
  **  (store_Z p zp )
) \/
(
forall (zx: Z) (zp: Z) (qv: Z) (rv: Z) (s: Z)  (PreH1 : (s = (-1))) (PreH2 : (zp > 0)) (PreH3 : (rv < 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (same_sign rv zx )),
  TT && emp 
|--
  “ (mod_norm_spec zp ((qv * zp ) + rv ) (rv + zp ) ) ”
  &&  emp
).

Definition mod_norm_gmp_entail_wit_3_split_goal_1 :=
forall (zx: Z) (zp: Z) (qv: Z) (rv: Z) (s: Z)  (PreH1 : (s = (-1))) (PreH2 : (zp > 0)) (PreH3 : (rv < 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (same_sign rv zx )),
  (mod_norm_spec zp ((qv * zp ) + rv ) (rv + zp ) )
.

Definition mod_norm_gmp_entail_wit_4_1 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (rv = 0)) (PreH3 : (retval = 0)) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (rv = 0)),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  (“ (retval >= 0) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= rv) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (same_sign rv zx ) ”
  &&  “ (mod_norm_spec zp zx rv ) ”
  &&  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp ))
  ||
  (“ (retval >= 0) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= rv) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (rv = 0) ”
  &&  “ (mod_norm_spec zp zx rv ) ”
  &&  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp ))
.

Definition mod_norm_gmp_entail_wit_4_2 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (rv = 0)) (PreH3 : (retval = 0)) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (same_sign rv zx )),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  (“ (retval >= 0) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= rv) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (same_sign rv zx ) ”
  &&  “ (mod_norm_spec zp zx rv ) ”
  &&  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp ))
  ||
  (“ (retval >= 0) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= rv) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (rv = 0) ”
  &&  “ (mod_norm_spec zp zx rv ) ”
  &&  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp ))
.

Definition mod_norm_gmp_entail_wit_4_3 :=
(
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (rv > 0)) (PreH3 : (retval = 1)) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (same_sign rv zx )),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (retval >= 0) ”
  &&  “ (zp > 0) ”
  &&  “ (0 <= rv) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (same_sign rv zx ) ”
  &&  “ (mod_norm_spec zp zx rv ) ”
  &&  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
) \/
(
forall (zx: Z) (zp: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (rv > 0)) (PreH3 : (retval = 1)) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (same_sign rv zx )),
  TT && emp 
|--
  “ (mod_norm_spec zp ((qv * zp ) + rv ) rv ) ”
  &&  emp
).

Definition mod_norm_gmp_entail_wit_4_3_split_goal_1 :=
forall (zx: Z) (zp: Z) (qv: Z) (rv: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : (rv > 0)) (PreH3 : (retval = 1)) (PreH4 : (zp > 0)) (PreH5 : (zx = ((qv * zp ) + rv ))) (PreH6 : ((Zabs (rv)) < (Zabs (zp)))) (PreH7 : (same_sign rv zx )),
  (mod_norm_spec zp ((qv * zp ) + rv ) rv )
.

Definition mod_norm_gmp_return_wit_1 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (rv: Z) (s: Z)  (PreH1 : (s = (-1))) (PreH2 : (zp > 0)) (PreH3 : (mod_norm_spec zp zx (rv + zp ) )),
  (store_Z r (rv + zp ) )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  EX (out: Z) ,
  “ (mod_norm_spec zp zx out ) ”
  &&  (store_Z r out )
  **  (store_Z x zx )
  **  (store_Z p zp )
.

Definition mod_norm_gmp_return_wit_2 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (s: Z)  (PreH1 : (s >= 0)) (PreH2 : (zp > 0)) (PreH3 : (0 <= rv)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (same_sign rv zx )) (PreH7 : (mod_norm_spec zp zx rv )),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  EX (out: Z) ,
  “ (mod_norm_spec zp zx out ) ”
  &&  (store_Z r out )
  **  (store_Z x zx )
  **  (store_Z p zp )
.

Definition mod_norm_gmp_return_wit_3 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (s: Z)  (PreH1 : (s >= 0)) (PreH2 : (zp > 0)) (PreH3 : (0 <= rv)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (rv = 0)) (PreH7 : (mod_norm_spec zp zx rv )),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  EX (out: Z) ,
  “ (mod_norm_spec zp zx out ) ”
  &&  (store_Z r out )
  **  (store_Z x zx )
  **  (store_Z p zp )
.

Definition mod_norm_gmp_partial_solve_wit_1 :=
forall (old: Z) (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z)  (PreH1 : (r <> 0)) (PreH2 : (zp > 0)),
  (store_Z r old )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (r <> 0) ”
  &&  “ (zp > 0) ”
  &&  (store_Z r old )
  **  (store_Z x zx )
  **  (store_Z p zp )
.

Definition mod_norm_gmp_partial_solve_wit_2 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z)  (PreH1 : (r <> 0)) (PreH2 : (zp > 0)),
  (store_Z r zx )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (r = r) ”
  &&  “ (r <> 0) ”
  &&  “ (zp <> 0) ”
  &&  “ (r <> 0) ”
  &&  “ (zp > 0) ”
  &&  (store_Z r zx )
  **  (store_Z p zp )
  **  (store_Z x zx )
.

Definition mod_norm_gmp_partial_solve_wit_3 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z)  (PreH1 : (zp > 0)) (PreH2 : (zx = ((qv * zp ) + rv ))) (PreH3 : ((Zabs (rv)) < (Zabs (zp)))) (PreH4 : (rv = 0)),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (zp > 0) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (rv = 0) ”
  &&  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
.

Definition mod_norm_gmp_partial_solve_wit_4 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z)  (PreH1 : (zp > 0)) (PreH2 : (zx = ((qv * zp ) + rv ))) (PreH3 : ((Zabs (rv)) < (Zabs (zp)))) (PreH4 : (same_sign rv zx )),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (zp > 0) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (same_sign rv zx ) ”
  &&  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
.

Definition mod_norm_gmp_partial_solve_wit_5 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (s: Z)  (PreH1 : (s = (-1))) (PreH2 : (zp > 0)) (PreH3 : (rv < 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (rv = 0)),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (r = r) ”
  &&  “ (s = (-1)) ”
  &&  “ (zp > 0) ”
  &&  “ (rv < 0) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (rv = 0) ”
  &&  (store_Z r rv )
  **  (store_Z p zp )
  **  (store_Z x zx )
.

Definition mod_norm_gmp_partial_solve_wit_6 :=
forall (zx: Z) (zp: Z) (r: Z) (x: Z) (p: Z) (qv: Z) (rv: Z) (s: Z)  (PreH1 : (s = (-1))) (PreH2 : (zp > 0)) (PreH3 : (rv < 0)) (PreH4 : (zx = ((qv * zp ) + rv ))) (PreH5 : ((Zabs (rv)) < (Zabs (zp)))) (PreH6 : (same_sign rv zx )),
  (store_Z r rv )
  **  (store_Z x zx )
  **  (store_Z p zp )
|--
  “ (r = r) ”
  &&  “ (s = (-1)) ”
  &&  “ (zp > 0) ”
  &&  “ (rv < 0) ”
  &&  “ (zx = ((qv * zp ) + rv )) ”
  &&  “ ((Zabs (rv)) < (Zabs (zp))) ”
  &&  “ (same_sign rv zx ) ”
  &&  (store_Z r rv )
  **  (store_Z p zp )
  **  (store_Z x zx )
.

Module Type VC_Correct.

Include gmp_Strategy_Correct.
Include gmp_optional_Strategy_Correct.
Include ge_gmp_array_Strategy_Correct.

Axiom proof_of_mod_norm_gmp_safety_wit_1 : mod_norm_gmp_safety_wit_1.
Axiom proof_of_mod_norm_gmp_safety_wit_2 : mod_norm_gmp_safety_wit_2.
Axiom proof_of_mod_norm_gmp_safety_wit_3 : mod_norm_gmp_safety_wit_3.
Axiom proof_of_mod_norm_gmp_safety_wit_4 : mod_norm_gmp_safety_wit_4.
Axiom proof_of_mod_norm_gmp_safety_wit_5 : mod_norm_gmp_safety_wit_5.
Axiom proof_of_mod_norm_gmp_safety_wit_6 : mod_norm_gmp_safety_wit_6.
Axiom proof_of_mod_norm_gmp_safety_wit_7 : mod_norm_gmp_safety_wit_7.
Axiom proof_of_mod_norm_gmp_safety_wit_8 : mod_norm_gmp_safety_wit_8.
Axiom proof_of_mod_norm_gmp_safety_wit_9 : mod_norm_gmp_safety_wit_9.
Axiom proof_of_mod_norm_gmp_safety_wit_10 : mod_norm_gmp_safety_wit_10.
Axiom proof_of_mod_norm_gmp_safety_wit_11 : mod_norm_gmp_safety_wit_11.
Axiom proof_of_mod_norm_gmp_entail_wit_1_1 : mod_norm_gmp_entail_wit_1_1.
Axiom proof_of_mod_norm_gmp_entail_wit_1_2 : mod_norm_gmp_entail_wit_1_2.
Axiom proof_of_mod_norm_gmp_entail_wit_2 : mod_norm_gmp_entail_wit_2.
Axiom proof_of_mod_norm_gmp_entail_wit_3 : mod_norm_gmp_entail_wit_3.
Axiom proof_of_mod_norm_gmp_entail_wit_4_1 : mod_norm_gmp_entail_wit_4_1.
Axiom proof_of_mod_norm_gmp_entail_wit_4_2 : mod_norm_gmp_entail_wit_4_2.
Axiom proof_of_mod_norm_gmp_entail_wit_4_3 : mod_norm_gmp_entail_wit_4_3.
Axiom proof_of_mod_norm_gmp_return_wit_1 : mod_norm_gmp_return_wit_1.
Axiom proof_of_mod_norm_gmp_return_wit_2 : mod_norm_gmp_return_wit_2.
Axiom proof_of_mod_norm_gmp_return_wit_3 : mod_norm_gmp_return_wit_3.
Axiom proof_of_mod_norm_gmp_partial_solve_wit_1 : mod_norm_gmp_partial_solve_wit_1.
Axiom proof_of_mod_norm_gmp_partial_solve_wit_2 : mod_norm_gmp_partial_solve_wit_2.
Axiom proof_of_mod_norm_gmp_partial_solve_wit_3 : mod_norm_gmp_partial_solve_wit_3.
Axiom proof_of_mod_norm_gmp_partial_solve_wit_4 : mod_norm_gmp_partial_solve_wit_4.
Axiom proof_of_mod_norm_gmp_partial_solve_wit_5 : mod_norm_gmp_partial_solve_wit_5.
Axiom proof_of_mod_norm_gmp_partial_solve_wit_6 : mod_norm_gmp_partial_solve_wit_6.

End VC_Correct.
