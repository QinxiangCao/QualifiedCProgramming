From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.alpha_equiv Require Import alpha_equiv_c_program.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.
From SimpleC.EE.Applications_human.alpha_equiv Require Import alpha_equiv_c_program_spec.
Import alpha_equiv_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import ast_lib.
Require Import thm_apply_lib.
Require Import malloc.
Require Import super_poly_sll2.
Local Open Scope sac_scope.

(*----- Function alpha_equiv -----*)

Definition alpha_equiv_safety_wit_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) ,
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_2 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_3 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 = 0)),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_4 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t2 = 0)) (PreH2 : (t1 <> 0)),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_5 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) <> (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_6 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_7 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (str1) (str2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (term1 = (TermVar (str1)))) (PreH5 : (term2 = (TermVar (str2)))) (PreH6 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t1 <> 0)) (PreH11 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_8 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition alpha_equiv_safety_wit_9 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : ((ctID (typ1)) <> (ctID (typ2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (term1 = (TermConst (typ1) (con1)))) (PreH5 : (term2 = (TermConst (typ2) (con2)))) (PreH6 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t1 <> 0)) (PreH11 : (0 <> (termtypeID (term1)))) (PreH12 : (1 = (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_10 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : ((ctID (typ1)) = (ctID (typ2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (term1 = (TermConst (typ1) (con1)))) (PreH5 : (term2 = (TermConst (typ2) (con2)))) (PreH6 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t1 <> 0)) (PreH11 : (0 <> (termtypeID (term1)))) (PreH12 : (1 = (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_11 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : ((ctID (typ1)) <> 0)) (PreH2 : ((ctID (typ1)) = (ctID (typ2)))) (PreH3 : (t1 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (term1 = (TermConst (typ1) (con1)))) (PreH6 : (term2 = (TermConst (typ2) (con2)))) (PreH7 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t1 <> 0)) (PreH12 : (0 <> (termtypeID (term1)))) (PreH13 : (1 = (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition alpha_equiv_safety_wit_12 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))) (PreH7 : (1 <> (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition alpha_equiv_safety_wit_13 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))) (PreH7 : (1 <> (termtypeID (term1)))) (PreH8 : (2 <> (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition alpha_equiv_safety_wit_14 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term)  (PreH1 : ((qtID (qt1)) <> (qtID (qt2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH5 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH6 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t1 <> 0)) (PreH11 : (0 <> (termtypeID (term1)))) (PreH12 : (1 <> (termtypeID (term1)))) (PreH13 : (2 <> (termtypeID (term1)))) (PreH14 : (3 = (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_string y1 qv1 )
  **  (store_term z1 qterm1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_15 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH2 : ((qtID (qt1)) = (qtID (qt2)))) (PreH3 : (t1 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH6 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH7 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t1 <> 0)) (PreH12 : (0 <> (termtypeID (term1)))) (PreH13 : (1 <> (termtypeID (term1)))) (PreH14 : (2 <> (termtypeID (term1)))) (PreH15 : (3 = (termtypeID (term1)))),
  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition alpha_equiv_safety_wit_16 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))) (PreH7 : (1 <> (termtypeID (term1)))) (PreH8 : (2 <> (termtypeID (term1)))) (PreH9 : (3 <> (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ False ”
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))) (PreH7 : (1 <> (termtypeID (term1)))) (PreH8 : (2 <> (termtypeID (term1)))) (PreH9 : (3 <> (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ False ”
).

Definition alpha_equiv_safety_wit_16_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))) (PreH7 : (1 <> (termtypeID (term1)))) (PreH8 : (2 <> (termtypeID (term1)))) (PreH9 : (3 <> (termtypeID (term1)))),
  ((( &( "t1" ) )) # Ptr  |-> t1)
  **  ((( &( "t2" ) )) # Ptr  |-> t2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ False ”
.

Definition alpha_equiv_return_wit_1 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (term_alpha_eqn (qterm1) ((term_subst_v (qv1) (qv2) (qterm2)))))) (PreH2 : (retval_2 <> 0)) (PreH3 : (y1 <> 0)) (PreH4 : (y2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH7 : ((qtID (qt1)) = (qtID (qt2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH11 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH12 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH13 : (t1 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (t1 <> 0)) (PreH17 : (0 <> (termtypeID (term1)))) (PreH18 : (1 <> (termtypeID (term1)))) (PreH19 : (2 <> (termtypeID (term1)))) (PreH20 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  “ (retval_3 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : (retval_3 = (term_alpha_eqn (qterm1) ((term_subst_v (qv1) (qv2) (qterm2)))))) (PreH10 : (retval_2 <> 0)) (PreH11 : (y1 <> 0)) (PreH12 : (y2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH15 : ((qtID (qt1)) = (qtID (qt2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH19 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 <> (termtypeID (term1)))) (PreH27 : (2 <> (termtypeID (term1)))) (PreH28 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  “ (retval_3 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_1_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : (retval_3 = (term_alpha_eqn (qterm1) ((term_subst_v (qv1) (qv2) (qterm2)))))) (PreH10 : (retval_2 <> 0)) (PreH11 : (y1 <> 0)) (PreH12 : (y2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH15 : ((qtID (qt1)) = (qtID (qt2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH19 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 <> (termtypeID (term1)))) (PreH27 : (2 <> (termtypeID (term1)))) (PreH28 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  “ (retval_3 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_1_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : (retval_3 = (term_alpha_eqn (qterm1) ((term_subst_v (qv1) (qv2) (qterm2)))))) (PreH10 : (retval_2 <> 0)) (PreH11 : (y1 <> 0)) (PreH12 : (y2 <> 0)) (PreH13 : (retval <> 0)) (PreH14 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH15 : ((qtID (qt1)) = (qtID (qt2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH19 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 <> (termtypeID (term1)))) (PreH27 : (2 <> (termtypeID (term1)))) (PreH28 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_2 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (term_alpha_eqn (qterm1) (qterm2)))) (PreH2 : (retval = 0)) (PreH3 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH4 : ((qtID (qt1)) = (qtID (qt2)))) (PreH5 : (t1 <> 0)) (PreH6 : (t2 <> 0)) (PreH7 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH8 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH9 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH10 : (t1 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (t2 <> 0)) (PreH13 : (t1 <> 0)) (PreH14 : (0 <> (termtypeID (term1)))) (PreH15 : (1 <> (termtypeID (term1)))) (PreH16 : (2 <> (termtypeID (term1)))) (PreH17 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  “ (retval_2 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : (retval_2 = (term_alpha_eqn (qterm1) (qterm2)))) (PreH10 : (retval = 0)) (PreH11 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH12 : ((qtID (qt1)) = (qtID (qt2)))) (PreH13 : (t1 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH16 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH17 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH18 : (t1 <> 0)) (PreH19 : (t2 <> 0)) (PreH20 : (t2 <> 0)) (PreH21 : (t1 <> 0)) (PreH22 : (0 <> (termtypeID (term1)))) (PreH23 : (1 <> (termtypeID (term1)))) (PreH24 : (2 <> (termtypeID (term1)))) (PreH25 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  “ (retval_2 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_2_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : (retval_2 = (term_alpha_eqn (qterm1) (qterm2)))) (PreH10 : (retval = 0)) (PreH11 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH12 : ((qtID (qt1)) = (qtID (qt2)))) (PreH13 : (t1 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH16 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH17 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH18 : (t1 <> 0)) (PreH19 : (t2 <> 0)) (PreH20 : (t2 <> 0)) (PreH21 : (t1 <> 0)) (PreH22 : (0 <> (termtypeID (term1)))) (PreH23 : (1 <> (termtypeID (term1)))) (PreH24 : (2 <> (termtypeID (term1)))) (PreH25 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  “ (retval_2 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_2_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : (retval_2 = (term_alpha_eqn (qterm1) (qterm2)))) (PreH10 : (retval = 0)) (PreH11 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH12 : ((qtID (qt1)) = (qtID (qt2)))) (PreH13 : (t1 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH16 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH17 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH18 : (t1 <> 0)) (PreH19 : (t2 <> 0)) (PreH20 : (t2 <> 0)) (PreH21 : (t1 <> 0)) (PreH22 : (0 <> (termtypeID (term1)))) (PreH23 : (1 <> (termtypeID (term1)))) (PreH24 : (2 <> (termtypeID (term1)))) (PreH25 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_3 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term)  (PreH1 : ((qtID (qt1)) <> (qtID (qt2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH5 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH6 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t1 <> 0)) (PreH11 : (0 <> (termtypeID (term1)))) (PreH12 : (1 <> (termtypeID (term1)))) (PreH13 : (2 <> (termtypeID (term1)))) (PreH14 : (3 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_string y1 qv1 )
  **  (store_term z1 qterm1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : ((qtID (qt1)) <> (qtID (qt2)))) (PreH10 : (t1 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH13 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH14 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH15 : (t1 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (t1 <> 0)) (PreH19 : (0 <> (termtypeID (term1)))) (PreH20 : (1 <> (termtypeID (term1)))) (PreH21 : (2 <> (termtypeID (term1)))) (PreH22 : (3 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_string y1 qv1 )
  **  (store_term z1 qterm1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_3_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : ((qtID (qt1)) <> (qtID (qt2)))) (PreH10 : (t1 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH13 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH14 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH15 : (t1 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (t1 <> 0)) (PreH19 : (0 <> (termtypeID (term1)))) (PreH20 : (1 <> (termtypeID (term1)))) (PreH21 : (2 <> (termtypeID (term1)))) (PreH22 : (3 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_string y1 qv1 )
  **  (store_term z1 qterm1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_3_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term)  (PreH1 : ((qtID (qt2)) <= INT_MAX)) (PreH2 : ((qtID (qt1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) <= INT_MAX)) (PreH4 : ((termtypeID (term1)) <= INT_MAX)) (PreH5 : ((qtID (qt2)) >= INT_MIN)) (PreH6 : ((qtID (qt1)) >= INT_MIN)) (PreH7 : ((termtypeID (term2)) >= INT_MIN)) (PreH8 : ((termtypeID (term1)) >= INT_MIN)) (PreH9 : ((qtID (qt1)) <> (qtID (qt2)))) (PreH10 : (t1 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH13 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH14 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH15 : (t1 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (t1 <> 0)) (PreH19 : (0 <> (termtypeID (term1)))) (PreH20 : (1 <> (termtypeID (term1)))) (PreH21 : (2 <> (termtypeID (term1)))) (PreH22 : (3 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_string y1 qv1 )
  **  (store_term z1 qterm1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_4 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH3 : (t1 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (term1 = (TermApply (lt1) (rt1)))) (PreH6 : (term2 = (TermApply (lt2) (rt2)))) (PreH7 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t1 <> 0)) (PreH12 : (0 <> (termtypeID (term1)))) (PreH13 : (1 <> (termtypeID (term1)))) (PreH14 : (2 = (termtypeID (term1)))),
  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermApply (lt1) (rt1)))) (PreH10 : (term2 = (TermApply (lt2) (rt2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 <> (termtypeID (term1)))) (PreH17 : (1 <> (termtypeID (term1)))) (PreH18 : (2 = (termtypeID (term1)))),
  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_4_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermApply (lt1) (rt1)))) (PreH10 : (term2 = (TermApply (lt2) (rt2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 <> (termtypeID (term1)))) (PreH17 : (1 <> (termtypeID (term1)))) (PreH18 : (2 = (termtypeID (term1)))),
  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_4_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermApply (lt1) (rt1)))) (PreH10 : (term2 = (TermApply (lt2) (rt2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 <> (termtypeID (term1)))) (PreH17 : (1 <> (termtypeID (term1)))) (PreH18 : (2 = (termtypeID (term1)))),
  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_5 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 = (term_alpha_eqn (rt1) (rt2)))) (PreH3 : (retval <> 0)) (PreH4 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH5 : (t1 <> 0)) (PreH6 : (t2 <> 0)) (PreH7 : (term1 = (TermApply (lt1) (rt1)))) (PreH8 : (term2 = (TermApply (lt2) (rt2)))) (PreH9 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH10 : (t1 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (t2 <> 0)) (PreH13 : (t1 <> 0)) (PreH14 : (0 <> (termtypeID (term1)))) (PreH15 : (1 <> (termtypeID (term1)))) (PreH16 : (2 = (termtypeID (term1)))),
  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = (term_alpha_eqn (rt1) (rt2)))) (PreH7 : (retval <> 0)) (PreH8 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (term1 = (TermApply (lt1) (rt1)))) (PreH12 : (term2 = (TermApply (lt2) (rt2)))) (PreH13 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t1 <> 0)) (PreH18 : (0 <> (termtypeID (term1)))) (PreH19 : (1 <> (termtypeID (term1)))) (PreH20 : (2 = (termtypeID (term1)))),
  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_5_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = (term_alpha_eqn (rt1) (rt2)))) (PreH7 : (retval <> 0)) (PreH8 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (term1 = (TermApply (lt1) (rt1)))) (PreH12 : (term2 = (TermApply (lt2) (rt2)))) (PreH13 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t1 <> 0)) (PreH18 : (0 <> (termtypeID (term1)))) (PreH19 : (1 <> (termtypeID (term1)))) (PreH20 : (2 = (termtypeID (term1)))),
  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_5_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval_2 <> 0)) (PreH6 : (retval_2 = (term_alpha_eqn (rt1) (rt2)))) (PreH7 : (retval <> 0)) (PreH8 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (term1 = (TermApply (lt1) (rt1)))) (PreH12 : (term2 = (TermApply (lt2) (rt2)))) (PreH13 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t1 <> 0)) (PreH18 : (0 <> (termtypeID (term1)))) (PreH19 : (1 <> (termtypeID (term1)))) (PreH20 : (2 = (termtypeID (term1)))),
  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_6 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = (term_alpha_eqn (rt1) (rt2)))) (PreH3 : (retval <> 0)) (PreH4 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH5 : (t1 <> 0)) (PreH6 : (t2 <> 0)) (PreH7 : (term1 = (TermApply (lt1) (rt1)))) (PreH8 : (term2 = (TermApply (lt2) (rt2)))) (PreH9 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH10 : (t1 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (t2 <> 0)) (PreH13 : (t1 <> 0)) (PreH14 : (0 <> (termtypeID (term1)))) (PreH15 : (1 <> (termtypeID (term1)))) (PreH16 : (2 = (termtypeID (term1)))),
  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval_2 = 0)) (PreH6 : (retval_2 = (term_alpha_eqn (rt1) (rt2)))) (PreH7 : (retval <> 0)) (PreH8 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (term1 = (TermApply (lt1) (rt1)))) (PreH12 : (term2 = (TermApply (lt2) (rt2)))) (PreH13 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t1 <> 0)) (PreH18 : (0 <> (termtypeID (term1)))) (PreH19 : (1 <> (termtypeID (term1)))) (PreH20 : (2 = (termtypeID (term1)))),
  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_6_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval_2 = 0)) (PreH6 : (retval_2 = (term_alpha_eqn (rt1) (rt2)))) (PreH7 : (retval <> 0)) (PreH8 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (term1 = (TermApply (lt1) (rt1)))) (PreH12 : (term2 = (TermApply (lt2) (rt2)))) (PreH13 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t1 <> 0)) (PreH18 : (0 <> (termtypeID (term1)))) (PreH19 : (1 <> (termtypeID (term1)))) (PreH20 : (2 = (termtypeID (term1)))),
  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_6_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval_2 = 0)) (PreH6 : (retval_2 = (term_alpha_eqn (rt1) (rt2)))) (PreH7 : (retval <> 0)) (PreH8 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (term1 = (TermApply (lt1) (rt1)))) (PreH12 : (term2 = (TermApply (lt2) (rt2)))) (PreH13 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (t1 <> 0)) (PreH18 : (0 <> (termtypeID (term1)))) (PreH19 : (1 <> (termtypeID (term1)))) (PreH20 : (2 = (termtypeID (term1)))),
  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_7 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : ((ctID (typ1)) <> 0)) (PreH2 : ((ctID (typ1)) = (ctID (typ2)))) (PreH3 : (t1 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (term1 = (TermConst (typ1) (con1)))) (PreH6 : (term2 = (TermConst (typ2) (con2)))) (PreH7 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t1 <> 0)) (PreH12 : (0 <> (termtypeID (term1)))) (PreH13 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : ((ctID (typ1)) <> 0)) (PreH14 : ((ctID (typ1)) = (ctID (typ2)))) (PreH15 : (t1 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (term1 = (TermConst (typ1) (con1)))) (PreH18 : (term2 = (TermConst (typ2) (con2)))) (PreH19 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH20 : (t1 <> 0)) (PreH21 : (t2 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t1 <> 0)) (PreH24 : (0 <> (termtypeID (term1)))) (PreH25 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_7_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : ((ctID (typ1)) <> 0)) (PreH14 : ((ctID (typ1)) = (ctID (typ2)))) (PreH15 : (t1 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (term1 = (TermConst (typ1) (con1)))) (PreH18 : (term2 = (TermConst (typ2) (con2)))) (PreH19 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH20 : (t1 <> 0)) (PreH21 : (t2 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t1 <> 0)) (PreH24 : (0 <> (termtypeID (term1)))) (PreH25 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_7_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : ((ctID (typ1)) <> 0)) (PreH14 : ((ctID (typ1)) = (ctID (typ2)))) (PreH15 : (t1 <> 0)) (PreH16 : (t2 <> 0)) (PreH17 : (term1 = (TermConst (typ1) (con1)))) (PreH18 : (term2 = (TermConst (typ2) (con2)))) (PreH19 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH20 : (t1 <> 0)) (PreH21 : (t2 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t1 <> 0)) (PreH24 : (0 <> (termtypeID (term1)))) (PreH25 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_8 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con1 <> con2)) (PreH2 : ((ctID (typ1)) = 0)) (PreH3 : ((ctID (typ1)) = (ctID (typ2)))) (PreH4 : (t1 <> 0)) (PreH5 : (t2 <> 0)) (PreH6 : (term1 = (TermConst (typ1) (con1)))) (PreH7 : (term2 = (TermConst (typ2) (con2)))) (PreH8 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (t1 <> 0)) (PreH13 : (0 <> (termtypeID (term1)))) (PreH14 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : (con1 <> con2)) (PreH14 : ((ctID (typ1)) = 0)) (PreH15 : ((ctID (typ1)) = (ctID (typ2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermConst (typ1) (con1)))) (PreH19 : (term2 = (TermConst (typ2) (con2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_8_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : (con1 <> con2)) (PreH14 : ((ctID (typ1)) = 0)) (PreH15 : ((ctID (typ1)) = (ctID (typ2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermConst (typ1) (con1)))) (PreH19 : (term2 = (TermConst (typ2) (con2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_8_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : (con1 <> con2)) (PreH14 : ((ctID (typ1)) = 0)) (PreH15 : ((ctID (typ1)) = (ctID (typ2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermConst (typ1) (con1)))) (PreH19 : (term2 = (TermConst (typ2) (con2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_9 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con1 = con2)) (PreH2 : ((ctID (typ1)) = 0)) (PreH3 : ((ctID (typ1)) = (ctID (typ2)))) (PreH4 : (t1 <> 0)) (PreH5 : (t2 <> 0)) (PreH6 : (term1 = (TermConst (typ1) (con1)))) (PreH7 : (term2 = (TermConst (typ2) (con2)))) (PreH8 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (t1 <> 0)) (PreH13 : (0 <> (termtypeID (term1)))) (PreH14 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : (con1 = con2)) (PreH14 : ((ctID (typ1)) = 0)) (PreH15 : ((ctID (typ1)) = (ctID (typ2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermConst (typ1) (con1)))) (PreH19 : (term2 = (TermConst (typ2) (con2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_9_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : (con1 = con2)) (PreH14 : ((ctID (typ1)) = 0)) (PreH15 : ((ctID (typ1)) = (ctID (typ2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermConst (typ1) (con1)))) (PreH19 : (term2 = (TermConst (typ2) (con2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_9_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : (con1 = con2)) (PreH14 : ((ctID (typ1)) = 0)) (PreH15 : ((ctID (typ1)) = (ctID (typ2)))) (PreH16 : (t1 <> 0)) (PreH17 : (t2 <> 0)) (PreH18 : (term1 = (TermConst (typ1) (con1)))) (PreH19 : (term2 = (TermConst (typ2) (con2)))) (PreH20 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH21 : (t1 <> 0)) (PreH22 : (t2 <> 0)) (PreH23 : (t2 <> 0)) (PreH24 : (t1 <> 0)) (PreH25 : (0 <> (termtypeID (term1)))) (PreH26 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_10 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : ((ctID (typ1)) <> (ctID (typ2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (term1 = (TermConst (typ1) (con1)))) (PreH5 : (term2 = (TermConst (typ2) (con2)))) (PreH6 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t1 <> 0)) (PreH11 : (0 <> (termtypeID (term1)))) (PreH12 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : ((ctID (typ1)) <> (ctID (typ2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (term1 = (TermConst (typ1) (con1)))) (PreH17 : (term2 = (TermConst (typ2) (con2)))) (PreH18 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH19 : (t1 <> 0)) (PreH20 : (t2 <> 0)) (PreH21 : (t2 <> 0)) (PreH22 : (t1 <> 0)) (PreH23 : (0 <> (termtypeID (term1)))) (PreH24 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_10_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : ((ctID (typ1)) <> (ctID (typ2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (term1 = (TermConst (typ1) (con1)))) (PreH17 : (term2 = (TermConst (typ2) (con2)))) (PreH18 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH19 : (t1 <> 0)) (PreH20 : (t2 <> 0)) (PreH21 : (t2 <> 0)) (PreH22 : (t1 <> 0)) (PreH23 : (0 <> (termtypeID (term1)))) (PreH24 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_10_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (con1: Z) (typ1: const_type) (con2: Z) (typ2: const_type)  (PreH1 : (con2 <= INT_MAX)) (PreH2 : (con1 <= INT_MAX)) (PreH3 : ((ctID (typ2)) <= INT_MAX)) (PreH4 : ((ctID (typ1)) <= INT_MAX)) (PreH5 : ((termtypeID (term2)) <= INT_MAX)) (PreH6 : ((termtypeID (term1)) <= INT_MAX)) (PreH7 : (con2 >= INT_MIN)) (PreH8 : (con1 >= INT_MIN)) (PreH9 : ((ctID (typ2)) >= INT_MIN)) (PreH10 : ((ctID (typ1)) >= INT_MIN)) (PreH11 : ((termtypeID (term2)) >= INT_MIN)) (PreH12 : ((termtypeID (term1)) >= INT_MIN)) (PreH13 : ((ctID (typ1)) <> (ctID (typ2)))) (PreH14 : (t1 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (term1 = (TermConst (typ1) (con1)))) (PreH17 : (term2 = (TermConst (typ2) (con2)))) (PreH18 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH19 : (t1 <> 0)) (PreH20 : (t2 <> 0)) (PreH21 : (t2 <> 0)) (PreH22 : (t1 <> 0)) (PreH23 : (0 <> (termtypeID (term1)))) (PreH24 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_11 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (list_Z_cmp (str1) (str2)))) (PreH3 : (t1 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (term1 = (TermVar (str1)))) (PreH6 : (term2 = (TermVar (str2)))) (PreH7 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t1 <> 0)) (PreH12 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (list_Z_cmp (str1) (str2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermVar (str1)))) (PreH10 : (term2 = (TermVar (str2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_11_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (list_Z_cmp (str1) (str2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermVar (str1)))) (PreH10 : (term2 = (TermVar (str2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_11_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (list_Z_cmp (str1) (str2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermVar (str1)))) (PreH10 : (term2 = (TermVar (str2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_12 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (str1) (str2)))) (PreH3 : (t1 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (term1 = (TermVar (str1)))) (PreH6 : (term2 = (TermVar (str2)))) (PreH7 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t1 <> 0)) (PreH12 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (list_Z_cmp (str1) (str2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermVar (str1)))) (PreH10 : (term2 = (TermVar (str2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_12_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (list_Z_cmp (str1) (str2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermVar (str1)))) (PreH10 : (term2 = (TermVar (str2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  “ (1 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_12_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : (retval = 0)) (PreH6 : (retval = (list_Z_cmp (str1) (str2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermVar (str1)))) (PreH10 : (term2 = (TermVar (str2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 = (termtypeID (term1)))),
  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_13 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) <> (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : ((termtypeID (term1)) <> (termtypeID (term2)))) (PreH6 : (t1 <> 0)) (PreH7 : (t2 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t1 <> 0)),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
).

Definition alpha_equiv_return_wit_13_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : ((termtypeID (term1)) <> (termtypeID (term2)))) (PreH6 : (t1 <> 0)) (PreH7 : (t2 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t1 <> 0)),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
.

Definition alpha_equiv_return_wit_13_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term2)) <= INT_MAX)) (PreH2 : ((termtypeID (term1)) <= INT_MAX)) (PreH3 : ((termtypeID (term2)) >= INT_MIN)) (PreH4 : ((termtypeID (term1)) >= INT_MIN)) (PreH5 : ((termtypeID (term1)) <> (termtypeID (term2)))) (PreH6 : (t1 <> 0)) (PreH7 : (t2 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t1 <> 0)),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_return_wit_14 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 = 0)),
  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z)  (PreH1 : (t1 = 0)),
  TT && emp 
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  emp
).

Definition alpha_equiv_return_wit_14_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z)  (PreH1 : (t1 = 0)),
  (0 = (term_alpha_eqn (term1) (term2)))
.

Definition alpha_equiv_return_wit_15 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t2 = 0)) (PreH2 : (t1 <> 0)),
  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t2 = 0)) (PreH2 : (t1 <> 0)),
  TT && emp 
|--
  “ (0 = (term_alpha_eqn (term1) (term2))) ”
  &&  emp
).

Definition alpha_equiv_return_wit_15_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t2 = 0)) (PreH2 : (t1 <> 0)),
  (0 = (term_alpha_eqn (term1) (term2)))
.

Definition alpha_equiv_partial_solve_wit_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t2 <> 0)) (PreH2 : (t1 <> 0)),
  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )
.

Definition alpha_equiv_partial_solve_wit_2 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ ((termtypeID (term1)) = 0) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 = (termtypeID (term1))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
.

Definition alpha_equiv_partial_solve_wit_3 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y: Z) (z: Z) (str1: (@list Z)) (str2: (@list Z))  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : (term1 = (TermVar (str1)))) (PreH4 : (term2 = (TermVar (str2)))) (PreH5 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH6 : (t1 <> 0)) (PreH7 : (t2 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t1 <> 0)) (PreH10 : (0 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
  **  (store_string y str1 )
  **  (store_string z str2 )
|--
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermVar (str1))) ”
  &&  “ (term2 = (TermVar (str2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 = (termtypeID (term1))) ”
  &&  (store_string y str1 )
  **  (store_string z str2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
.

Definition alpha_equiv_partial_solve_wit_4 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))) (PreH7 : (1 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ ((termtypeID (term1)) = 1) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 = (termtypeID (term1))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
.

Definition alpha_equiv_partial_solve_wit_5 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))) (PreH7 : (1 <> (termtypeID (term1)))) (PreH8 : (2 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ ((termtypeID (term1)) = 2) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 = (termtypeID (term1))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
.

Definition alpha_equiv_partial_solve_wit_6 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : (term1 = (TermApply (lt1) (rt1)))) (PreH4 : (term2 = (TermApply (lt2) (rt2)))) (PreH5 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH6 : (t1 <> 0)) (PreH7 : (t2 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t1 <> 0)) (PreH10 : (0 <> (termtypeID (term1)))) (PreH11 : (1 <> (termtypeID (term1)))) (PreH12 : (2 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term y1 lt1 )
  **  (store_term z1 rt1 )
  **  (store_term y2 lt2 )
  **  (store_term z2 rt2 )
|--
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermApply (lt1) (rt1))) ”
  &&  “ (term2 = (TermApply (lt2) (rt2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 = (termtypeID (term1))) ”
  &&  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
.

Definition alpha_equiv_partial_solve_wit_7 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (lt1: term) (rt1: term) (y2: Z) (z2: Z) (lt2: term) (rt2: term) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (term_alpha_eqn (lt1) (lt2)))) (PreH3 : (t1 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (term1 = (TermApply (lt1) (rt1)))) (PreH6 : (term2 = (TermApply (lt2) (rt2)))) (PreH7 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t1 <> 0)) (PreH12 : (0 <> (termtypeID (term1)))) (PreH13 : (1 <> (termtypeID (term1)))) (PreH14 : (2 = (termtypeID (term1)))),
  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
|--
  “ (retval <> 0) ”
  &&  “ (retval = (term_alpha_eqn (lt1) (lt2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermApply (lt1) (rt1))) ”
  &&  “ (term2 = (TermApply (lt2) (rt2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 = (termtypeID (term1))) ”
  &&  (store_term z1 rt1 )
  **  (store_term z2 rt2 )
  **  (store_term y1 lt1 )
  **  (store_term y2 lt2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
.

Definition alpha_equiv_partial_solve_wit_8 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (t2 <> 0)) (PreH5 : (t1 <> 0)) (PreH6 : (0 <> (termtypeID (term1)))) (PreH7 : (1 <> (termtypeID (term1)))) (PreH8 : (2 <> (termtypeID (term1)))) (PreH9 : (3 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ ((termtypeID (term1)) = 3) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 <> (termtypeID (term1))) ”
  &&  “ (3 = (termtypeID (term1))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
.

Definition alpha_equiv_partial_solve_wit_9 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term)  (PreH1 : ((qtID (qt1)) = (qtID (qt2)))) (PreH2 : (t1 <> 0)) (PreH3 : (t2 <> 0)) (PreH4 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH5 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH6 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (t1 <> 0)) (PreH11 : (0 <> (termtypeID (term1)))) (PreH12 : (1 <> (termtypeID (term1)))) (PreH13 : (2 <> (termtypeID (term1)))) (PreH14 : (3 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_string y1 qv1 )
  **  (store_term z1 qterm1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
|--
  “ ((qtID (qt1)) = (qtID (qt2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 <> (termtypeID (term1))) ”
  &&  “ (3 = (termtypeID (term1))) ”
  &&  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
.

Definition alpha_equiv_partial_solve_wit_10 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH3 : ((qtID (qt1)) = (qtID (qt2)))) (PreH4 : (t1 <> 0)) (PreH5 : (t2 <> 0)) (PreH6 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH7 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH8 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (t1 <> 0)) (PreH13 : (0 <> (termtypeID (term1)))) (PreH14 : (1 <> (termtypeID (term1)))) (PreH15 : (2 <> (termtypeID (term1)))) (PreH16 : (3 = (termtypeID (term1)))),
  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
|--
  “ (retval = 0) ”
  &&  “ (retval = (list_Z_cmp (qv1) (qv2))) ”
  &&  “ ((qtID (qt1)) = (qtID (qt2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 <> (termtypeID (term1))) ”
  &&  “ (3 = (termtypeID (term1))) ”
  &&  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
.

Definition alpha_equiv_partial_solve_wit_11 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH3 : ((qtID (qt1)) = (qtID (qt2)))) (PreH4 : (t1 <> 0)) (PreH5 : (t2 <> 0)) (PreH6 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH7 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH8 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH9 : (t1 <> 0)) (PreH10 : (t2 <> 0)) (PreH11 : (t2 <> 0)) (PreH12 : (t1 <> 0)) (PreH13 : (0 <> (termtypeID (term1)))) (PreH14 : (1 <> (termtypeID (term1)))) (PreH15 : (2 <> (termtypeID (term1)))) (PreH16 : (3 = (termtypeID (term1)))),
  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
|--
  “ (retval <> 0) ”
  &&  “ (retval = (list_Z_cmp (qv1) (qv2))) ”
  &&  “ ((qtID (qt1)) = (qtID (qt2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 <> (termtypeID (term1))) ”
  &&  “ (3 = (termtypeID (term1))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  (store_string y1 qv1 )
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
.

Definition alpha_equiv_partial_solve_wit_12 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z)  (PreH1 : (y1 <> 0)) (PreH2 : (y2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH5 : ((qtID (qt1)) = (qtID (qt2)))) (PreH6 : (t1 <> 0)) (PreH7 : (t2 <> 0)) (PreH8 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH9 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH10 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH11 : (t1 <> 0)) (PreH12 : (t2 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t1 <> 0)) (PreH15 : (0 <> (termtypeID (term1)))) (PreH16 : (1 <> (termtypeID (term1)))) (PreH17 : (2 <> (termtypeID (term1)))) (PreH18 : (3 = (termtypeID (term1)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
|--
  “ (y1 <> 0) ”
  &&  “ (y2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = (list_Z_cmp (qv1) (qv2))) ”
  &&  “ ((qtID (qt1)) = (qtID (qt2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 <> (termtypeID (term1))) ”
  &&  “ (3 = (termtypeID (term1))) ”
  &&  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
.

Definition alpha_equiv_partial_solve_wit_13 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (y1 <> 0)) (PreH3 : (y2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH6 : ((qtID (qt1)) = (qtID (qt2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH10 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 <> (termtypeID (term1)))) (PreH17 : (1 <> (termtypeID (term1)))) (PreH18 : (2 <> (termtypeID (term1)))) (PreH19 : (3 = (termtypeID (term1)))),
  (store_term z2 qterm2 )
  **  (store_term retval_2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
|--
  “ (y1 <> 0) ”
  &&  “ (y2 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (y1 <> 0) ”
  &&  “ (y2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = (list_Z_cmp (qv1) (qv2))) ”
  &&  “ ((qtID (qt1)) = (qtID (qt2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 <> (termtypeID (term1))) ”
  &&  “ (3 = (termtypeID (term1))) ”
  &&  (store_term retval_2 qterm2 )
  **  (store_string y2 qv2 )
  **  (store_string y1 qv1 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
.

Definition alpha_equiv_partial_solve_wit_14 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (y1 <> 0)) (PreH3 : (y2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH6 : ((qtID (qt1)) = (qtID (qt2)))) (PreH7 : (t1 <> 0)) (PreH8 : (t2 <> 0)) (PreH9 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH10 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH11 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH12 : (t1 <> 0)) (PreH13 : (t2 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t1 <> 0)) (PreH16 : (0 <> (termtypeID (term1)))) (PreH17 : (1 <> (termtypeID (term1)))) (PreH18 : (2 <> (termtypeID (term1)))) (PreH19 : (3 = (termtypeID (term1)))),
  (store_term retval_2 (term_subst_v (qv1) (qv2) (qterm2)) )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
|--
  “ (retval_2 <> 0) ”
  &&  “ (y1 <> 0) ”
  &&  “ (y2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = (list_Z_cmp (qv1) (qv2))) ”
  &&  “ ((qtID (qt1)) = (qtID (qt2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 <> (termtypeID (term1))) ”
  &&  “ (3 = (termtypeID (term1))) ”
  &&  (store_term z1 qterm1 )
  **  (store_term retval_2 (term_subst_v (qv1) (qv2) (qterm2)) )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
.

Definition alpha_equiv_partial_solve_wit_15 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) (y1: Z) (z1: Z) (qt1: quant_type) (qv1: (@list Z)) (qterm1: term) (y2: Z) (z2: Z) (qt2: quant_type) (qv2: (@list Z)) (qterm2: term) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 = (term_alpha_eqn (qterm1) ((term_subst_v (qv1) (qv2) (qterm2)))))) (PreH2 : (retval_2 <> 0)) (PreH3 : (y1 <> 0)) (PreH4 : (y2 <> 0)) (PreH5 : (retval <> 0)) (PreH6 : (retval = (list_Z_cmp (qv1) (qv2)))) (PreH7 : ((qtID (qt1)) = (qtID (qt2)))) (PreH8 : (t1 <> 0)) (PreH9 : (t2 <> 0)) (PreH10 : (term1 = (TermQuant (qt1) (qv1) (qterm1)))) (PreH11 : (term2 = (TermQuant (qt2) (qv2) (qterm2)))) (PreH12 : ((termtypeID (term1)) = (termtypeID (term2)))) (PreH13 : (t1 <> 0)) (PreH14 : (t2 <> 0)) (PreH15 : (t2 <> 0)) (PreH16 : (t1 <> 0)) (PreH17 : (0 <> (termtypeID (term1)))) (PreH18 : (1 <> (termtypeID (term1)))) (PreH19 : (2 <> (termtypeID (term1)))) (PreH20 : (3 = (termtypeID (term1)))),
  (store_term z1 qterm1 )
  **  (store_term retval_2 (term_subst_v (qv1) (qv2) (qterm2)) )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
|--
  “ (retval_3 = (term_alpha_eqn (qterm1) ((term_subst_v (qv1) (qv2) (qterm2))))) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (y1 <> 0) ”
  &&  “ (y2 <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval = (list_Z_cmp (qv1) (qv2))) ”
  &&  “ ((qtID (qt1)) = (qtID (qt2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  “ ((termtypeID (term1)) = (termtypeID (term2))) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  “ (0 <> (termtypeID (term1))) ”
  &&  “ (1 <> (termtypeID (term1))) ”
  &&  “ (2 <> (termtypeID (term1))) ”
  &&  “ (3 = (termtypeID (term1))) ”
  &&  (store_term retval_2 (term_subst_v (qv1) (qv2) (qterm2)) )
  **  (store_term z1 qterm1 )
  **  (store_string y1 qv1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
.

Definition alpha_equiv_which_implies_wit_1 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) ,
  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z) ,
  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (t2 <> 0) ”
  &&  “ (t1 <> 0) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
).

Definition alpha_equiv_which_implies_wit_1_split_goal_1 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) ,
  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (t2 <> 0) ”
.

Definition alpha_equiv_which_implies_wit_1_split_goal_2 :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) ,
  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  “ (t1 <> 0) ”
.

Definition alpha_equiv_which_implies_wit_1_split_goal_spatial :=
forall (term1: term) (term2: term) (t1: Z) (t2: Z) ,
  (store_term t1 term1 )
  **  (store_term t2 term2 )
|--
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
.

Definition alpha_equiv_which_implies_wit_2 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : ((termtypeID (term1)) = 0)) (PreH4 : ((termtypeID (term1)) = (termtypeID (term2)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  EX (y: Z)  (z: Z)  (str1: (@list Z))  (str2: (@list Z)) ,
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermVar (str1))) ”
  &&  “ (term2 = (TermVar (str2))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
  **  (store_string y str1 )
  **  (store_string z str2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : ((termtypeID (term1)) = 0)) (PreH4 : ((termtypeID (term1)) = (termtypeID (term2)))),
  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  EX (y: Z)  (z: Z)  (str1: (@list Z))  (str2: (@list Z)) ,
  “ (valid_string str2 ) ”
  &&  “ (valid_string str1 ) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermVar (str1))) ”
  &&  “ (term2 = (TermVar (str2))) ”
  &&  (CharArray.full z ((string_length (str2)) + 1 ) (c_string (str2)) )
  **  (CharArray.full y ((string_length (str1)) + 1 ) (c_string (str1)) )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Var")) # Ptr  |-> z)
).

Definition alpha_equiv_which_implies_wit_3 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : ((termtypeID (term1)) = 1)) (PreH4 : ((termtypeID (term1)) = (termtypeID (term2)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  EX (con1: Z)  (typ1: const_type)  (con2: Z)  (typ2: const_type) ,
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermConst (typ1) (con1))) ”
  &&  “ (term2 = (TermConst (typ2) (con2))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : ((termtypeID (term1)) = 1)) (PreH4 : ((termtypeID (term1)) = (termtypeID (term2)))),
  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  EX (con1: Z)  (typ1: const_type)  (con2: Z)  (typ2: const_type) ,
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermConst (typ1) (con1))) ”
  &&  “ (term2 = (TermConst (typ2) (con2))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con2)
).

Definition alpha_equiv_which_implies_wit_4 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : ((termtypeID (term1)) = 2)) (PreH4 : ((termtypeID (term1)) = (termtypeID (term2)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  EX (y1: Z)  (z1: Z)  (lt1: term)  (rt1: term)  (y2: Z)  (z2: Z)  (lt2: term)  (rt2: term) ,
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermApply (lt1) (rt1))) ”
  &&  “ (term2 = (TermApply (lt2) (rt2))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term y1 lt1 )
  **  (store_term z1 rt1 )
  **  (store_term y2 lt2 )
  **  (store_term z2 rt2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : ((termtypeID (term1)) = 2)) (PreH4 : ((termtypeID (term1)) = (termtypeID (term2)))),
  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  EX (y1: Z)  (z1: Z)  (lt1: term)  (rt1: term)  (y2: Z)  (z2: Z)  (lt2: term)  (rt2: term) ,
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermApply (lt1) (rt1))) ”
  &&  “ (term2 = (TermApply (lt2) (rt2))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z2)
  **  (store_term y1 lt1 )
  **  (store_term z1 rt1 )
  **  (store_term y2 lt2 )
  **  (store_term z2 rt2 )
).

Definition alpha_equiv_which_implies_wit_5 :=
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : ((termtypeID (term1)) = 3)) (PreH4 : ((termtypeID (term1)) = (termtypeID (term2)))),
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  EX (y1: Z)  (z1: Z)  (qt1: quant_type)  (qv1: (@list Z))  (qterm1: term)  (y2: Z)  (z2: Z)  (qt2: quant_type)  (qv2: (@list Z))  (qterm2: term) ,
  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "type")) # Int  |-> (termtypeID (term2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_string y1 qv1 )
  **  (store_term z1 qterm1 )
  **  (store_string y2 qv2 )
  **  (store_term z2 qterm2 )
) \/
(
forall (term1: term) (term2: term) (t1: Z) (t2: Z)  (PreH1 : (t1 <> 0)) (PreH2 : (t2 <> 0)) (PreH3 : ((termtypeID (term1)) = 3)) (PreH4 : ((termtypeID (term1)) = (termtypeID (term2)))),
  (store_term' t1 term1 )
  **  (store_term' t2 term2 )
|--
  EX (y1: Z)  (z1: Z)  (qt1: quant_type)  (qv1: (@list Z))  (qterm1: term)  (y2: Z)  (z2: Z)  (qt2: quant_type)  (qv2: (@list Z))  (qterm2: term) ,
  “ (valid_string qv2 ) ”
  &&  “ (valid_string qv1 ) ”
  &&  “ (t1 <> 0) ”
  &&  “ (t2 <> 0) ”
  &&  “ (term1 = (TermQuant (qt1) (qv1) (qterm1))) ”
  &&  “ (term2 = (TermQuant (qt2) (qv2) (qterm2))) ”
  &&  (CharArray.full y2 ((string_length (qv2)) + 1 ) (c_string (qv2)) )
  **  (CharArray.full y1 ((string_length (qv1)) + 1 ) (c_string (qv1)) )
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt1)))
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt2)))
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y2)
  **  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z1)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z2)
  **  (store_term z1 qterm1 )
  **  (store_term z2 qterm2 )
).

Definition alpha_equiv_which_implies_wit_6 :=
(
forall (term1: term) (term2: term) (qv1: (@list Z)) (qv2: (@list Z)) (t1: Z) (v: Z) (t2: Z) (v_2: Z) ,
  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> v)
  **  (store_string v qv1 )
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> v_2)
  **  (store_string v_2 qv2 )
|--
  “ (v <> 0) ”
  &&  “ (v_2 <> 0) ”
  &&  ((&(((RE_const (t1) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> v)
  **  ((&(((RE_const (t2) (FET_struct "term"))) ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> v_2)
  **  (store_string v qv1 )
  **  (store_string v_2 qv2 )
) \/
(
forall (term1: term) (term2: term) (v: Z) (v_2: Z) ,
  TT && emp 
|--
  “ (v_2 <> 0) ”
  &&  “ (v <> 0) ”
  &&  emp
).

Definition alpha_equiv_which_implies_wit_6_split_goal_1 :=
forall (term1: term) (term2: term) (v: Z) ,
  (v <> 0)
.

Definition alpha_equiv_which_implies_wit_6_split_goal_2 :=
forall (term1: term) (term2: term) (v: Z) ,
  (v <> 0)
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.

Axiom proof_of_alpha_equiv_safety_wit_1 : alpha_equiv_safety_wit_1.
Axiom proof_of_alpha_equiv_safety_wit_2 : alpha_equiv_safety_wit_2.
Axiom proof_of_alpha_equiv_safety_wit_3 : alpha_equiv_safety_wit_3.
Axiom proof_of_alpha_equiv_safety_wit_4 : alpha_equiv_safety_wit_4.
Axiom proof_of_alpha_equiv_safety_wit_5 : alpha_equiv_safety_wit_5.
Axiom proof_of_alpha_equiv_safety_wit_6 : alpha_equiv_safety_wit_6.
Axiom proof_of_alpha_equiv_safety_wit_7 : alpha_equiv_safety_wit_7.
Axiom proof_of_alpha_equiv_safety_wit_8 : alpha_equiv_safety_wit_8.
Axiom proof_of_alpha_equiv_safety_wit_9 : alpha_equiv_safety_wit_9.
Axiom proof_of_alpha_equiv_safety_wit_10 : alpha_equiv_safety_wit_10.
Axiom proof_of_alpha_equiv_safety_wit_11 : alpha_equiv_safety_wit_11.
Axiom proof_of_alpha_equiv_safety_wit_12 : alpha_equiv_safety_wit_12.
Axiom proof_of_alpha_equiv_safety_wit_13 : alpha_equiv_safety_wit_13.
Axiom proof_of_alpha_equiv_safety_wit_14 : alpha_equiv_safety_wit_14.
Axiom proof_of_alpha_equiv_safety_wit_15 : alpha_equiv_safety_wit_15.
Axiom proof_of_alpha_equiv_safety_wit_16 : alpha_equiv_safety_wit_16.
Axiom proof_of_alpha_equiv_return_wit_1 : alpha_equiv_return_wit_1.
Axiom proof_of_alpha_equiv_return_wit_2 : alpha_equiv_return_wit_2.
Axiom proof_of_alpha_equiv_return_wit_3 : alpha_equiv_return_wit_3.
Axiom proof_of_alpha_equiv_return_wit_4 : alpha_equiv_return_wit_4.
Axiom proof_of_alpha_equiv_return_wit_5 : alpha_equiv_return_wit_5.
Axiom proof_of_alpha_equiv_return_wit_6 : alpha_equiv_return_wit_6.
Axiom proof_of_alpha_equiv_return_wit_7 : alpha_equiv_return_wit_7.
Axiom proof_of_alpha_equiv_return_wit_8 : alpha_equiv_return_wit_8.
Axiom proof_of_alpha_equiv_return_wit_9 : alpha_equiv_return_wit_9.
Axiom proof_of_alpha_equiv_return_wit_10 : alpha_equiv_return_wit_10.
Axiom proof_of_alpha_equiv_return_wit_11 : alpha_equiv_return_wit_11.
Axiom proof_of_alpha_equiv_return_wit_12 : alpha_equiv_return_wit_12.
Axiom proof_of_alpha_equiv_return_wit_13 : alpha_equiv_return_wit_13.
Axiom proof_of_alpha_equiv_return_wit_14 : alpha_equiv_return_wit_14.
Axiom proof_of_alpha_equiv_return_wit_15 : alpha_equiv_return_wit_15.
Axiom proof_of_alpha_equiv_partial_solve_wit_1 : alpha_equiv_partial_solve_wit_1.
Axiom proof_of_alpha_equiv_partial_solve_wit_2 : alpha_equiv_partial_solve_wit_2.
Axiom proof_of_alpha_equiv_partial_solve_wit_3 : alpha_equiv_partial_solve_wit_3.
Axiom proof_of_alpha_equiv_partial_solve_wit_4 : alpha_equiv_partial_solve_wit_4.
Axiom proof_of_alpha_equiv_partial_solve_wit_5 : alpha_equiv_partial_solve_wit_5.
Axiom proof_of_alpha_equiv_partial_solve_wit_6 : alpha_equiv_partial_solve_wit_6.
Axiom proof_of_alpha_equiv_partial_solve_wit_7 : alpha_equiv_partial_solve_wit_7.
Axiom proof_of_alpha_equiv_partial_solve_wit_8 : alpha_equiv_partial_solve_wit_8.
Axiom proof_of_alpha_equiv_partial_solve_wit_9 : alpha_equiv_partial_solve_wit_9.
Axiom proof_of_alpha_equiv_partial_solve_wit_10 : alpha_equiv_partial_solve_wit_10.
Axiom proof_of_alpha_equiv_partial_solve_wit_11 : alpha_equiv_partial_solve_wit_11.
Axiom proof_of_alpha_equiv_partial_solve_wit_12 : alpha_equiv_partial_solve_wit_12.
Axiom proof_of_alpha_equiv_partial_solve_wit_13 : alpha_equiv_partial_solve_wit_13.
Axiom proof_of_alpha_equiv_partial_solve_wit_14 : alpha_equiv_partial_solve_wit_14.
Axiom proof_of_alpha_equiv_partial_solve_wit_15 : alpha_equiv_partial_solve_wit_15.
Axiom proof_of_alpha_equiv_which_implies_wit_1 : alpha_equiv_which_implies_wit_1.
Axiom proof_of_alpha_equiv_which_implies_wit_2 : alpha_equiv_which_implies_wit_2.
Axiom proof_of_alpha_equiv_which_implies_wit_3 : alpha_equiv_which_implies_wit_3.
Axiom proof_of_alpha_equiv_which_implies_wit_4 : alpha_equiv_which_implies_wit_4.
Axiom proof_of_alpha_equiv_which_implies_wit_5 : alpha_equiv_which_implies_wit_5.
Axiom proof_of_alpha_equiv_which_implies_wit_6 : alpha_equiv_which_implies_wit_6.

End VC_Correct.
