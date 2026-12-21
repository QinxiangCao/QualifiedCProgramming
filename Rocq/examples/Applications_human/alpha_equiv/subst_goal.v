From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.alpha_equiv Require Import subst_c_program.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.
From SimpleC.EE.Applications_human.alpha_equiv Require Import subst_c_program_spec.
Import subst_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import ast_lib.
Require Import thm_apply_lib.
Require Import malloc.
Require Import super_poly_sll2.
Local Open Scope sac_scope.

(*----- Function subst_var -----*)

Definition subst_var_safety_wit_1 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition subst_var_safety_wit_2 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition subst_var_safety_wit_3 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition subst_var_safety_wit_4 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition subst_var_safety_wit_5 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ False ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ False ”
).

Definition subst_var_safety_wit_5_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ False ”
.

Definition subst_var_return_wit_1 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (list_Z_cmp (var) (src_str)))) (PreH4 : (t <> 0)) (PreH5 : (trm = (TermVar (var)))) (PreH6 : (t <> 0)) (PreH7 : (den <> 0)) (PreH8 : (src <> 0)) (PreH9 : (t <> 0)) (PreH10 : (0 = (termtypeID (trm)))),
  (store_string den den_str )
  **  (store_string retval_2 den_str )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> retval_2)
|--
  “ (t = t) ”
  &&  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (list_Z_cmp (var) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermVar (var)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 = (termtypeID (trm)))),
  (store_string retval_2 den_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_1_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (list_Z_cmp (var) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermVar (var)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 = (termtypeID (trm)))),
  (store_string retval_2 den_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_return_wit_2 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string den den_str )
|--
  “ (t = t) ”
  &&  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_2_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_return_wit_3 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermConst (typ) (con)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (t = t) ”
  &&  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (con <= INT_MAX)) (PreH2 : ((ctID (typ)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) <= INT_MAX)) (PreH4 : (con >= INT_MIN)) (PreH5 : ((ctID (typ)) >= INT_MIN)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : (t <> 0)) (PreH8 : (trm = (TermConst (typ) (con)))) (PreH9 : (t <> 0)) (PreH10 : (den <> 0)) (PreH11 : (src <> 0)) (PreH12 : (t <> 0)) (PreH13 : (0 <> (termtypeID (trm)))) (PreH14 : (1 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_3_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (con <= INT_MAX)) (PreH2 : ((ctID (typ)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) <= INT_MAX)) (PreH4 : (con >= INT_MIN)) (PreH5 : ((ctID (typ)) >= INT_MIN)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : (t <> 0)) (PreH8 : (trm = (TermConst (typ) (con)))) (PreH9 : (t <> 0)) (PreH10 : (den <> 0)) (PreH11 : (src <> 0)) (PreH12 : (t <> 0)) (PreH13 : (0 <> (termtypeID (trm)))) (PreH14 : (1 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_return_wit_4 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  (store_term z (term_subst_v (den_str) (src_str) (rt)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
  **  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
|--
  “ (t = t) ”
  &&  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term z (term_subst_v (den_str) (src_str) (rt)) )
  **  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_4_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term z (term_subst_v (den_str) (src_str) (rt)) )
  **  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_return_wit_5 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval <> 0)),
  (store_term z (term_subst_v (den_str) (src_str) (qterm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
  **  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
|--
  “ (t = t) ”
  &&  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_term z (term_subst_v (den_str) (src_str) (qterm)) )
  **  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_5_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_term z (term_subst_v (den_str) (src_str) (qterm)) )
  **  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_return_wit_6 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval = 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_string den den_str )
|--
  “ (t = t) ”
  &&  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval = 0)),
  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_6_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval = 0)),
  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_partial_solve_wit_1 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (den <> 0)) (PreH2 : (src <> 0)) (PreH3 : (t <> 0)),
  (store_term t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  (store_term t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_2 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ ((termtypeID (trm)) = 0) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_3 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z))  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermVar (var)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  (store_string y var )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_4_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string den den_str )
|--
  “ (y <> 0) ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string den den_str )
|--
  “ (y <> 0) ”
).

Definition subst_var_partial_solve_wit_4_pure_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string den den_str )
|--
  “ (y <> 0) ”
.

Definition subst_var_partial_solve_wit_4_aux :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string den den_str )
|--
  “ (y <> 0) ”
  &&  “ (retval = 0) ”
  &&  “ (retval = (list_Z_cmp (var) (src_str))) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  (store_string y var )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_4 := subst_var_partial_solve_wit_4_pure -> subst_var_partial_solve_wit_4_aux.

Definition subst_var_partial_solve_wit_5 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string den den_str )
|--
  “ (retval = 0) ”
  &&  “ (retval = (list_Z_cmp (var) (src_str))) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  (store_string den den_str )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
.

Definition subst_var_partial_solve_wit_6 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ ((termtypeID (trm)) = 1) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_7 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ ((termtypeID (trm)) = 2) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_8_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (y <> 0) ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (y <> 0) ”
).

Definition subst_var_partial_solve_wit_8_pure_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (y <> 0) ”
.

Definition subst_var_partial_solve_wit_8_aux :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 = (termtypeID (trm))) ”
  &&  (store_term y lt )
  **  (store_string src src_str )
  **  (store_string den den_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
.

Definition subst_var_partial_solve_wit_8 := subst_var_partial_solve_wit_8_pure -> subst_var_partial_solve_wit_8_aux.

Definition subst_var_partial_solve_wit_9_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ (z <> 0) ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ (z <> 0) ”
).

Definition subst_var_partial_solve_wit_9_pure_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ (z <> 0) ”
.

Definition subst_var_partial_solve_wit_9_aux :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
|--
  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 = (termtypeID (trm))) ”
  &&  (store_term z rt )
  **  (store_string src src_str )
  **  (store_string den den_str )
  **  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
.

Definition subst_var_partial_solve_wit_9 := subst_var_partial_solve_wit_9_pure -> subst_var_partial_solve_wit_9_aux.

Definition subst_var_partial_solve_wit_10 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ ((termtypeID (trm)) = 3) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 <> (termtypeID (trm))) ”
  &&  “ (3 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_11 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 <> (termtypeID (trm)))) (PreH10 : (3 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  (store_string src src_str )
  **  (store_string den den_str )
|--
  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 <> (termtypeID (trm))) ”
  &&  “ (3 = (termtypeID (trm))) ”
  &&  (store_string y qvar )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_12_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string den den_str )
|--
  “ (z <> 0) ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string den den_str )
|--
  “ (z <> 0) ”
).

Definition subst_var_partial_solve_wit_12_pure_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string den den_str )
|--
  “ (z <> 0) ”
.

Definition subst_var_partial_solve_wit_12_aux :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_string den den_str )
|--
  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (retval = (list_Z_cmp (qvar) (src_str))) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 <> (termtypeID (trm))) ”
  &&  “ (3 = (termtypeID (trm))) ”
  &&  “ (retval <> 0) ”
  &&  (store_term z qterm )
  **  (store_string src src_str )
  **  (store_string den den_str )
  **  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
.

Definition subst_var_partial_solve_wit_12 := subst_var_partial_solve_wit_12_pure -> subst_var_partial_solve_wit_12_aux.

Definition subst_var_which_implies_wit_1 :=
(
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
) \/
(
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
).

Definition subst_var_which_implies_wit_1_split_goal_1 :=
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
.

Definition subst_var_which_implies_wit_1_split_goal_spatial :=
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
.

Definition subst_var_which_implies_wit_2 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 0)) (PreH2 : (t <> 0)),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (var: (@list Z)) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
) \/
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 0)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (y: Z)  (var: (@list Z)) ,
  “ (valid_string var ) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  (CharArray.full y ((string_length (var)) + 1 ) (c_string (var)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
).

Definition subst_var_which_implies_wit_3 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 1)) (PreH2 : (t <> 0)),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (con: Z)  (typ: const_type) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermConst (typ) (con))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
) \/
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 1)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (con: Z)  (typ: const_type) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermConst (typ) (con))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
).

Definition subst_var_which_implies_wit_4 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 2)) (PreH2 : (t <> 0)),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (lt: term)  (rt: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
) \/
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 2)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (lt: term)  (rt: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
).

Definition subst_var_which_implies_wit_5 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 3)) (PreH2 : (t <> 0)),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (qt: quant_type)  (qvar: (@list Z))  (qterm: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
) \/
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 3)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (qt: quant_type)  (qvar: (@list Z))  (qterm: term) ,
  “ (valid_string qvar ) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  (CharArray.full y ((string_length (qvar)) + 1 ) (c_string (qvar)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
).

(*----- Function subst_term -----*)

Definition subst_term_safety_wit_1 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition subst_term_safety_wit_2 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition subst_term_safety_wit_3 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition subst_term_safety_wit_4 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition subst_term_safety_wit_5 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ False ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ False ”
).

Definition subst_term_safety_wit_5_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 <> (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ False ”
.

Definition subst_term_return_wit_1 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (list_Z_cmp (var) (src_str)))) (PreH4 : (t <> 0)) (PreH5 : (trm = (TermVar (var)))) (PreH6 : (t <> 0)) (PreH7 : (den <> 0)) (PreH8 : (src <> 0)) (PreH9 : (t <> 0)) (PreH10 : (0 = (termtypeID (trm)))),
  (store_term den den_term )
  **  (store_term retval_2 den_term )
  **  (store_string src src_str )
|--
  (store_term retval_2 (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (list_Z_cmp (var) (src_str)))) (PreH4 : (t <> 0)) (PreH5 : (trm = (TermVar (var)))) (PreH6 : (t <> 0)) (PreH7 : (den <> 0)) (PreH8 : (src <> 0)) (PreH9 : (t <> 0)) (PreH10 : (0 = (termtypeID (trm)))),
  (store_term den den_term )
  **  (store_term retval_2 den_term )
|--
  (store_term retval_2 (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_1_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (list_Z_cmp (var) (src_str)))) (PreH4 : (t <> 0)) (PreH5 : (trm = (TermVar (var)))) (PreH6 : (t <> 0)) (PreH7 : (den <> 0)) (PreH8 : (src <> 0)) (PreH9 : (t <> 0)) (PreH10 : (0 = (termtypeID (trm)))),
  (store_term den den_term )
  **  (store_term retval_2 den_term )
|--
  (store_term retval_2 (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
.

Definition subst_term_return_wit_2 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_2_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
.

Definition subst_term_return_wit_3 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermConst (typ) (con)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (con <= INT_MAX)) (PreH2 : ((ctID (typ)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) <= INT_MAX)) (PreH4 : (con >= INT_MIN)) (PreH5 : ((ctID (typ)) >= INT_MIN)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : (t <> 0)) (PreH8 : (trm = (TermConst (typ) (con)))) (PreH9 : (t <> 0)) (PreH10 : (den <> 0)) (PreH11 : (src <> 0)) (PreH12 : (t <> 0)) (PreH13 : (0 <> (termtypeID (trm)))) (PreH14 : (1 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_3_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (con <= INT_MAX)) (PreH2 : ((ctID (typ)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) <= INT_MAX)) (PreH4 : (con >= INT_MIN)) (PreH5 : ((ctID (typ)) >= INT_MIN)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : (t <> 0)) (PreH8 : (trm = (TermConst (typ) (con)))) (PreH9 : (t <> 0)) (PreH10 : (den <> 0)) (PreH11 : (src <> 0)) (PreH12 : (t <> 0)) (PreH13 : (0 <> (termtypeID (trm)))) (PreH14 : (1 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
.

Definition subst_term_return_wit_4 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (lt: term) (rt: term) (retval: Z) (retval_2: Z)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  (store_term retval_2 (term_subst_t (den_term) (src_str) (rt)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
  **  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (lt: term) (rt: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term retval_2 (term_subst_t (den_term) (src_str) (rt)) )
  **  (store_term den den_term )
  **  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_4_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (lt: term) (rt: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term retval_2 (term_subst_t (den_term) (src_str) (rt)) )
  **  (store_term den den_term )
  **  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
.

Definition subst_term_return_wit_5 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z) (retval_2: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval <> 0)),
  (store_term retval_2 (term_subst_t (den_term) (src_str) (qterm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
  **  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z) (retval_2: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_term retval_2 (term_subst_t (den_term) (src_str) (qterm)) )
  **  (store_term den den_term )
  **  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_5_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z) (retval_2: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_term retval_2 (term_subst_t (den_term) (src_str) (qterm)) )
  **  (store_term den den_term )
  **  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
.

Definition subst_term_return_wit_6 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval = 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval = 0)),
  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_6_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval = 0)),
  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_1 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (den <> 0)) (PreH2 : (src <> 0)) (PreH3 : (t <> 0)),
  (store_term t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  (store_term t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_2 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ ((termtypeID (trm)) = 0) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_3 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z))  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermVar (var)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  (store_string y var )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_4 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
|--
  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  “ (retval = 0) ”
  &&  “ (retval = (list_Z_cmp (var) (src_str))) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_5 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_term t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (retval = 0) ”
  &&  “ (retval = (list_Z_cmp (var) (src_str))) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  (store_term t (TermVar (var)) )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_6 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (retval = 0) ”
  &&  “ (retval = (list_Z_cmp (var) (src_str))) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 = (termtypeID (trm))) ”
  &&  (store_term den den_term )
  **  (store_string src src_str )
.

Definition subst_term_partial_solve_wit_7 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ ((termtypeID (trm)) = 1) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_8 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ ((termtypeID (trm)) = 2) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_9_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (y <> 0) ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (y <> 0) ”
).

Definition subst_term_partial_solve_wit_9_pure_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (y <> 0) ”
.

Definition subst_term_partial_solve_wit_9_aux :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (y <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 = (termtypeID (trm))) ”
  &&  (store_term y lt )
  **  (store_string src src_str )
  **  (store_term den den_term )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
.

Definition subst_term_partial_solve_wit_9 := subst_term_partial_solve_wit_9_pure -> subst_term_partial_solve_wit_9_aux.

Definition subst_term_partial_solve_wit_10_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (z: Z) (lt: term) (rt: term) (retval: Z)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ (z <> 0) ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (z: Z) (lt: term) (rt: term) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ (z <> 0) ”
).

Definition subst_term_partial_solve_wit_10_pure_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (z: Z) (lt: term) (rt: term) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ (z <> 0) ”
.

Definition subst_term_partial_solve_wit_10_aux :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (z: Z) (lt: term) (rt: term) (retval: Z)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term z rt )
|--
  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 = (termtypeID (trm))) ”
  &&  (store_term z rt )
  **  (store_string src src_str )
  **  (store_term den den_term )
  **  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
.

Definition subst_term_partial_solve_wit_10 := subst_term_partial_solve_wit_10_pure -> subst_term_partial_solve_wit_10_aux.

Definition subst_term_partial_solve_wit_11 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ ((termtypeID (trm)) = 3) ”
  &&  “ (t <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 <> (termtypeID (trm))) ”
  &&  “ (3 = (termtypeID (trm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_12 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 <> (termtypeID (trm)))) (PreH10 : (3 = (termtypeID (trm)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 <> (termtypeID (trm))) ”
  &&  “ (3 = (termtypeID (trm))) ”
  &&  (store_string y qvar )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_13_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_term den den_term )
|--
  “ (z <> 0) ”
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_term den den_term )
|--
  “ (z <> 0) ”
).

Definition subst_term_partial_solve_wit_13_pure_split_goal_1 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  ((( &( "den" ) )) # Ptr  |-> den)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_term den den_term )
|--
  “ (z <> 0) ”
.

Definition subst_term_partial_solve_wit_13_aux :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_term den den_term )
|--
  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (retval = (list_Z_cmp (qvar) (src_str))) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  “ (t <> 0) ”
  &&  “ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  “ (0 <> (termtypeID (trm))) ”
  &&  “ (1 <> (termtypeID (trm))) ”
  &&  “ (2 <> (termtypeID (trm))) ”
  &&  “ (3 = (termtypeID (trm))) ”
  &&  “ (retval <> 0) ”
  &&  (store_term z qterm )
  **  (store_string src src_str )
  **  (store_term den den_term )
  **  (store_string y qvar )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
.

Definition subst_term_partial_solve_wit_13 := subst_term_partial_solve_wit_13_pure -> subst_term_partial_solve_wit_13_aux.

Definition subst_term_which_implies_wit_1 :=
(
forall (trm: term) (den_term: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
) \/
(
forall (trm: term) (den_term: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
).

Definition subst_term_which_implies_wit_1_split_goal_1 :=
forall (trm: term) (den_term: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
.

Definition subst_term_which_implies_wit_1_split_goal_spatial :=
forall (trm: term) (den_term: term) (t: Z) ,
  (store_term t trm )
|--
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
.

Definition subst_term_which_implies_wit_2 :=
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 0)) (PreH2 : (t <> 0)),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (var: (@list Z)) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
) \/
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 0)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (y: Z)  (var: (@list Z)) ,
  “ (valid_string var ) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  (CharArray.full y ((string_length (var)) + 1 ) (c_string (var)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
).

Definition subst_term_which_implies_wit_3 :=
(
forall (trm: term) (den_term: term) (y: Z) (var: (@list Z)) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermVar (var)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
|--
  (store_term t trm )
) \/
(
forall (trm: term) (den_term: term) (y: Z) (var: (@list Z)) (t: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
|--
  (store_term t trm )
).

Definition subst_term_which_implies_wit_3_split_goal_spatial :=
forall (trm: term) (den_term: term) (y: Z) (var: (@list Z)) (t: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
|--
  (store_term t trm )
.

Definition subst_term_which_implies_wit_4 :=
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 1)) (PreH2 : (t <> 0)),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (con: Z)  (typ: const_type) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermConst (typ) (con))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
) \/
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 1)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (con: Z)  (typ: const_type) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermConst (typ) (con))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
).

Definition subst_term_which_implies_wit_5 :=
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 2)) (PreH2 : (t <> 0)),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (lt: term)  (rt: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
) \/
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 2)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (lt: term)  (rt: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
).

Definition subst_term_which_implies_wit_6 :=
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 3)) (PreH2 : (t <> 0)),
  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (qt: quant_type)  (qvar: (@list Z))  (qterm: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
) \/
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 3)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (qt: quant_type)  (qvar: (@list Z))  (qterm: term) ,
  “ (valid_string qvar ) ”
  &&  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  (CharArray.full y ((string_length (qvar)) + 1 ) (c_string (qvar)) )
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&(((RE_const (t) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
).

Module Type VC_Correct.

Include safeexec_Strategy_Correct.

Axiom proof_of_subst_var_safety_wit_1 : subst_var_safety_wit_1.
Axiom proof_of_subst_var_safety_wit_2 : subst_var_safety_wit_2.
Axiom proof_of_subst_var_safety_wit_3 : subst_var_safety_wit_3.
Axiom proof_of_subst_var_safety_wit_4 : subst_var_safety_wit_4.
Axiom proof_of_subst_var_safety_wit_5 : subst_var_safety_wit_5.
Axiom proof_of_subst_var_return_wit_1 : subst_var_return_wit_1.
Axiom proof_of_subst_var_return_wit_2 : subst_var_return_wit_2.
Axiom proof_of_subst_var_return_wit_3 : subst_var_return_wit_3.
Axiom proof_of_subst_var_return_wit_4 : subst_var_return_wit_4.
Axiom proof_of_subst_var_return_wit_5 : subst_var_return_wit_5.
Axiom proof_of_subst_var_return_wit_6 : subst_var_return_wit_6.
Axiom proof_of_subst_var_partial_solve_wit_1 : subst_var_partial_solve_wit_1.
Axiom proof_of_subst_var_partial_solve_wit_2 : subst_var_partial_solve_wit_2.
Axiom proof_of_subst_var_partial_solve_wit_3 : subst_var_partial_solve_wit_3.
Axiom proof_of_subst_var_partial_solve_wit_4_pure : subst_var_partial_solve_wit_4_pure.
Axiom proof_of_subst_var_partial_solve_wit_4 : subst_var_partial_solve_wit_4.
Axiom proof_of_subst_var_partial_solve_wit_5 : subst_var_partial_solve_wit_5.
Axiom proof_of_subst_var_partial_solve_wit_6 : subst_var_partial_solve_wit_6.
Axiom proof_of_subst_var_partial_solve_wit_7 : subst_var_partial_solve_wit_7.
Axiom proof_of_subst_var_partial_solve_wit_8_pure : subst_var_partial_solve_wit_8_pure.
Axiom proof_of_subst_var_partial_solve_wit_8 : subst_var_partial_solve_wit_8.
Axiom proof_of_subst_var_partial_solve_wit_9_pure : subst_var_partial_solve_wit_9_pure.
Axiom proof_of_subst_var_partial_solve_wit_9 : subst_var_partial_solve_wit_9.
Axiom proof_of_subst_var_partial_solve_wit_10 : subst_var_partial_solve_wit_10.
Axiom proof_of_subst_var_partial_solve_wit_11 : subst_var_partial_solve_wit_11.
Axiom proof_of_subst_var_partial_solve_wit_12_pure : subst_var_partial_solve_wit_12_pure.
Axiom proof_of_subst_var_partial_solve_wit_12 : subst_var_partial_solve_wit_12.
Axiom proof_of_subst_var_which_implies_wit_1 : subst_var_which_implies_wit_1.
Axiom proof_of_subst_var_which_implies_wit_2 : subst_var_which_implies_wit_2.
Axiom proof_of_subst_var_which_implies_wit_3 : subst_var_which_implies_wit_3.
Axiom proof_of_subst_var_which_implies_wit_4 : subst_var_which_implies_wit_4.
Axiom proof_of_subst_var_which_implies_wit_5 : subst_var_which_implies_wit_5.
Axiom proof_of_subst_term_safety_wit_1 : subst_term_safety_wit_1.
Axiom proof_of_subst_term_safety_wit_2 : subst_term_safety_wit_2.
Axiom proof_of_subst_term_safety_wit_3 : subst_term_safety_wit_3.
Axiom proof_of_subst_term_safety_wit_4 : subst_term_safety_wit_4.
Axiom proof_of_subst_term_safety_wit_5 : subst_term_safety_wit_5.
Axiom proof_of_subst_term_return_wit_1 : subst_term_return_wit_1.
Axiom proof_of_subst_term_return_wit_2 : subst_term_return_wit_2.
Axiom proof_of_subst_term_return_wit_3 : subst_term_return_wit_3.
Axiom proof_of_subst_term_return_wit_4 : subst_term_return_wit_4.
Axiom proof_of_subst_term_return_wit_5 : subst_term_return_wit_5.
Axiom proof_of_subst_term_return_wit_6 : subst_term_return_wit_6.
Axiom proof_of_subst_term_partial_solve_wit_1 : subst_term_partial_solve_wit_1.
Axiom proof_of_subst_term_partial_solve_wit_2 : subst_term_partial_solve_wit_2.
Axiom proof_of_subst_term_partial_solve_wit_3 : subst_term_partial_solve_wit_3.
Axiom proof_of_subst_term_partial_solve_wit_4 : subst_term_partial_solve_wit_4.
Axiom proof_of_subst_term_partial_solve_wit_5 : subst_term_partial_solve_wit_5.
Axiom proof_of_subst_term_partial_solve_wit_6 : subst_term_partial_solve_wit_6.
Axiom proof_of_subst_term_partial_solve_wit_7 : subst_term_partial_solve_wit_7.
Axiom proof_of_subst_term_partial_solve_wit_8 : subst_term_partial_solve_wit_8.
Axiom proof_of_subst_term_partial_solve_wit_9_pure : subst_term_partial_solve_wit_9_pure.
Axiom proof_of_subst_term_partial_solve_wit_9 : subst_term_partial_solve_wit_9.
Axiom proof_of_subst_term_partial_solve_wit_10_pure : subst_term_partial_solve_wit_10_pure.
Axiom proof_of_subst_term_partial_solve_wit_10 : subst_term_partial_solve_wit_10.
Axiom proof_of_subst_term_partial_solve_wit_11 : subst_term_partial_solve_wit_11.
Axiom proof_of_subst_term_partial_solve_wit_12 : subst_term_partial_solve_wit_12.
Axiom proof_of_subst_term_partial_solve_wit_13_pure : subst_term_partial_solve_wit_13_pure.
Axiom proof_of_subst_term_partial_solve_wit_13 : subst_term_partial_solve_wit_13.
Axiom proof_of_subst_term_which_implies_wit_1 : subst_term_which_implies_wit_1.
Axiom proof_of_subst_term_which_implies_wit_2 : subst_term_which_implies_wit_2.
Axiom proof_of_subst_term_which_implies_wit_3 : subst_term_which_implies_wit_3.
Axiom proof_of_subst_term_which_implies_wit_4 : subst_term_which_implies_wit_4.
Axiom proof_of_subst_term_which_implies_wit_5 : subst_term_which_implies_wit_5.
Axiom proof_of_subst_term_which_implies_wit_6 : subst_term_which_implies_wit_6.

End VC_Correct.
