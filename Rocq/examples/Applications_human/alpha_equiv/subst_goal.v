From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import ast_lib.
Require Import thm_apply_lib.
Require Import malloc.
Require Import super_poly_sll2.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module thm_apply.
Definition high_level_spec : naive_C_Rules.Spec ([ * struct "term";  * struct "var_sub_list";  * struct "term"],  * struct "solve_res")%ctype :=
  fun F =>
ALL (t: term),
ALL (l: (@list var_sub)),
ALL (g: term),
HoareFun ([ * struct "term";  * struct "var_sub_list";  * struct "term"],  * struct "solve_res")%ctype
  (fun '((_ as thm), ((_ as lis), (_ as goal))) =>
  ((store_term thm t )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )))
  (fun '((_ as thm), ((_ as lis), (_ as goal))) retval =>
  (EX (t_after: term) ,
  (store_term thm t_after )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval (thm_app_result (t) (l) (g)) )))
  F.
End thm_apply.
Module check_list_gen.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * struct "term"],  * struct "term_list")%ctype :=
  fun F =>
ALL (theo: term),
ALL (targ: term),
ALL (X: ((term * (@list term)) -> (unit -> Prop))),
HoareFun ([ * struct "term";  * struct "term"],  * struct "term_list")%ctype
  (fun '((_ as thm), (_ as target)) =>
  (“ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_rel (theo) (targ)) X ) ”
  &&  (store_term thm theo )
  **  (store_term target targ )))
  (fun '((_ as thm), (_ as target)) retval =>
  (EX (t: term)  (l: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (term * (@list term))) ((makepair (t) (l)))) X ) ”
  &&  (store_term target targ )
  **  (sll_term_list retval l )))
  F.
End check_list_gen.
Module separate_imply.
Definition default : naive_C_Rules.Spec ([ * struct "term"],  * struct "imply_prop")%ctype :=
  fun F =>
ALL (trm: term),
HoareFun ([ * struct "term"],  * struct "imply_prop")%ctype
  (fun t =>
  ((store_term t trm )))
  (fun t retval =>
  ((store_imply_res retval (sep_impl (trm)) )
  **  (store_term t trm )))
  F.
End separate_imply.
Module sub_thm.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * struct "var_sub_list"],  * struct "term")%ctype :=
  fun F =>
ALL (t: term),
ALL (l: (@list var_sub)),
HoareFun ([ * struct "term";  * struct "var_sub_list"],  * struct "term")%ctype
  (fun '((_ as thm), (_ as lis)) =>
  ((store_term thm t )
  **  (sll_var_sub_list lis l )))
  (fun '((_ as thm), (_ as lis)) retval =>
  ((sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )))
  F.
End sub_thm.
Module alpha_equiv.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * struct "term"], i32)%ctype :=
  fun F =>
ALL (term1: term),
ALL (term2: term),
HoareFun ([ * struct "term";  * struct "term"], i32)%ctype
  (fun '((_ as t1), (_ as t2)) =>
  ((store_term t1 term1 )
  **  (store_term t2 term2 )))
  (fun '((_ as t1), (_ as t2)) retval =>
  (“ (retval = (term_alpha_eqn (term1) (term2))) ”
  &&  (store_term t1 term1 )
  **  (store_term t2 term2 )))
  F.
End alpha_equiv.
Module subst_term.
Definition implementation : naive_C_Rules.Spec ([ * struct "term";  * i8;  * struct "term"],  * struct "term")%ctype :=
  fun F =>
ALL (trm: term),
ALL (src_str: (@list Z)),
ALL (den_term: term),
HoareFun ([ * struct "term";  * i8;  * struct "term"],  * struct "term")%ctype
  (fun '((_ as den), ((_ as src), (_ as t))) =>
  (“ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  (store_term t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )))
  (fun '((_ as den), ((_ as src), (_ as t))) retval =>
  ((store_term retval (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )))
  F.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * i8;  * struct "term"],  * struct "term")%ctype :=
  fun F =>
ALL (trm: term),
ALL (src_str: (@list Z)),
ALL (den_term: term),
HoareFun ([ * struct "term";  * i8;  * struct "term"],  * struct "term")%ctype
  (fun '((_ as den), ((_ as src), (_ as t))) =>
  (“ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  (store_term t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )))
  (fun '((_ as den), ((_ as src), (_ as t))) retval =>
  ((store_term retval (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )))
  F.
End subst_term.
Module subst_var.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8;  * struct "term"],  * struct "term")%ctype :=
  fun F =>
ALL (trm: term),
ALL (src_str: (@list Z)),
ALL (den_str: (@list Z)),
HoareFun ([ * i8;  * i8;  * struct "term"],  * struct "term")%ctype
  (fun '((_ as den), ((_ as src), (_ as t))) =>
  (“ (den <> 0) ”
  &&  “ (src <> 0) ”
  &&  “ (t <> 0) ”
  &&  (store_term t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )))
  (fun '((_ as den), ((_ as src), (_ as t))) retval =>
  (“ (retval = t) ”
  &&  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )))
  F.
End subst_var.
Module strcmp.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (str1: (@list Z)),
ALL (str2: (@list Z)),
HoareFun ([ * i8;  * i8], i32)%ctype
  (fun '((_ as s1), (_ as s2)) =>
  ((store_string s1 str1 )
  **  (store_string s2 str2 )))
  (fun '((_ as s1), (_ as s2)) retval =>
  (“ (retval = (list_Z_cmp (str1) (str2))) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )))
  F.
End strcmp.
Module strdup.
Definition default : naive_C_Rules.Spec ([ * i8],  * i8)%ctype :=
  fun F =>
ALL (str: (@list Z)),
HoareFun ([ * i8],  * i8)%ctype
  (fun s =>
  ((store_string s str )))
  (fun s retval =>
  (“ (retval <> 0) ”
  &&  (store_string s str )
  **  (store_string retval str )))
  F.
End strdup.
Module free_term_list.
Definition default : naive_C_Rules.Spec ([ * struct "term_list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "term_list"], void)%ctype
  (fun list_2 =>
  (EX (l: (@list term)) ,
  (sll_term_list list_2 l )))
  (fun list_2 (_ : unit) =>
  (TT && emp ))
  F.
End free_term_list.
Module free_term.
Definition default : naive_C_Rules.Spec ([ * struct "term"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "term"], void)%ctype
  (fun t =>
  (EX (_term: term) ,
  (store_term t _term )))
  (fun t (_ : unit) =>
  (TT && emp ))
  F.
End free_term.
Module free_imply_prop.
Definition default : naive_C_Rules.Spec ([ * struct "imply_prop"], void)%ctype :=
  fun F =>
ALL (term1: term),
ALL (term2: term),
ALL (t1: Z),
ALL (t2: Z),
HoareFun ([ * struct "imply_prop"], void)%ctype
  (fun p =>
  ((store_ImplyProp p t1 t2 term1 term2 )))
  (fun p (_ : unit) =>
  ((store_term t1 term1 )
  **  (store_term t2 term2 )))
  F.
End free_imply_prop.
Module free_str.
Definition default : naive_C_Rules.Spec ([ * i8], void)%ctype :=
  fun F =>
HoareFun ([ * i8], void)%ctype
  (fun s =>
  (EX (n: (@list Z)) ,
  “ (s <> 0) ”
  &&  (store_string s n )))
  (fun s (_ : unit) =>
  (TT && emp ))
  F.
End free_str.
Module copy_term_list.
Definition default : naive_C_Rules.Spec ([ * struct "term_list"],  * struct "term_list")%ctype :=
  fun F =>
ALL (l: (@list term)),
HoareFun ([ * struct "term_list"],  * struct "term_list")%ctype
  (fun list_2 =>
  ((sll_term_list list_2 l )))
  (fun list_2 retval =>
  (“ (retval <> 0) ”
  &&  (sll_term_list list_2 l )
  **  (sll_term_list retval l )))
  F.
End copy_term_list.
Module copy_term.
Definition default : naive_C_Rules.Spec ([ * struct "term"],  * struct "term")%ctype :=
  fun F =>
ALL (_term: term),
HoareFun ([ * struct "term"],  * struct "term")%ctype
  (fun t =>
  ((store_term t _term )))
  (fun t retval =>
  (“ (retval <> 0) ”
  &&  (store_term t _term )
  **  (store_term retval _term )))
  F.
End copy_term.
Module createImplyProp.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * struct "term"],  * struct "imply_prop")%ctype :=
  fun F =>
ALL (term1: term),
ALL (term2: term),
HoareFun ([ * struct "term";  * struct "term"],  * struct "imply_prop")%ctype
  (fun '((_ as t1), (_ as t2)) =>
  ((store_term t1 term1 )
  **  (store_term t2 term2 )))
  (fun '((_ as t1), (_ as t2)) retval =>
  (EX (t1': Z)  (t2': Z) ,
  (store_term t1 term1 )
  **  (store_term t2 term2 )
  **  (store_ImplyProp retval t1' t2' term1 term2 )))
  F.
End createImplyProp.
Module malloc_solve_res.
Definition default : naive_C_Rules.Spec ([],  * struct "solve_res")%ctype :=
  fun F =>
HoareFun ([],  * struct "solve_res")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  (store_solve_res retval (SRBool (0)) )))
  F.
End malloc_solve_res.
Module malloc_term_list.
Definition default : naive_C_Rules.Spec ([],  * struct "term_list")%ctype :=
  fun F =>
HoareFun ([],  * struct "term_list")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "term_list" ->ₛ "element")) # Ptr  |-> 0)
  **  ((&((retval)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)))
  F.
End malloc_term_list.
End Specs.

Module FnPtrSpec.
Module thm_apply.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "thm_apply" ) ) Specs.thm_apply.high_level_spec.
End thm_apply.
Module check_list_gen.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_list_gen" ) ) Specs.check_list_gen.default.
End check_list_gen.
Module separate_imply.
Definition default : Assertion :=
  func_ptr_spec ( &( "separate_imply" ) ) Specs.separate_imply.default.
End separate_imply.
Module sub_thm.
Definition default : Assertion :=
  func_ptr_spec ( &( "sub_thm" ) ) Specs.sub_thm.default.
End sub_thm.
Module alpha_equiv.
Definition default : Assertion :=
  func_ptr_spec ( &( "alpha_equiv" ) ) Specs.alpha_equiv.default.
End alpha_equiv.
Module subst_term.
Definition implementation : Assertion :=
  func_ptr_spec ( &( "subst_term" ) ) Specs.subst_term.implementation.
Definition default : Assertion :=
  func_ptr_spec ( &( "subst_term" ) ) Specs.subst_term.default.
End subst_term.
Module subst_var.
Definition default : Assertion :=
  func_ptr_spec ( &( "subst_var" ) ) Specs.subst_var.default.
End subst_var.
Module strcmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "strcmp" ) ) Specs.strcmp.default.
End strcmp.
Module strdup.
Definition default : Assertion :=
  func_ptr_spec ( &( "strdup" ) ) Specs.strdup.default.
End strdup.
Module free_term_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_term_list" ) ) Specs.free_term_list.default.
End free_term_list.
Module free_term.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_term" ) ) Specs.free_term.default.
End free_term.
Module free_imply_prop.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_imply_prop" ) ) Specs.free_imply_prop.default.
End free_imply_prop.
Module free_str.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_str" ) ) Specs.free_str.default.
End free_str.
Module copy_term_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_term_list" ) ) Specs.copy_term_list.default.
End copy_term_list.
Module copy_term.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_term" ) ) Specs.copy_term.default.
End copy_term.
Module createImplyProp.
Definition default : Assertion :=
  func_ptr_spec ( &( "createImplyProp" ) ) Specs.createImplyProp.default.
End createImplyProp.
Module malloc_solve_res.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_solve_res" ) ) Specs.malloc_solve_res.default.
End malloc_solve_res.
Module malloc_term_list.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_term_list" ) ) Specs.malloc_term_list.default.
End malloc_term_list.
End FnPtrSpec.

(*----- Function subst_var -----*)

Definition subst_var_safety_wit_1 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> retval_2)
|--
  “ (t = t) ”
  &&  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
  **  (store_string den den_str )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (list_Z_cmp (var) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermVar (var)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 = (termtypeID (trm)))),
  (store_string retval_2 den_str )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_1_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (var: (@list Z)) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (list_Z_cmp (var) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermVar (var)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 = (termtypeID (trm)))),
  (store_string retval_2 den_str )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_return_wit_2 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_2_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_return_wit_3 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermConst (typ) (con)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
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
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_3_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (con <= INT_MAX)) (PreH2 : ((ctID (typ)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) <= INT_MAX)) (PreH4 : (con >= INT_MIN)) (PreH5 : ((ctID (typ)) >= INT_MIN)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : (t <> 0)) (PreH8 : (trm = (TermConst (typ) (con)))) (PreH9 : (t <> 0)) (PreH10 : (den <> 0)) (PreH11 : (src <> 0)) (PreH12 : (t <> 0)) (PreH13 : (0 <> (termtypeID (trm)))) (PreH14 : (1 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_4_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term z (term_subst_v (den_str) (src_str) (rt)) )
  **  (store_term y (term_subst_v (den_str) (src_str) (lt)) )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_5_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_term z (term_subst_v (den_str) (src_str) (qterm)) )
  **  (store_string y qvar )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
.

Definition subst_var_return_wit_6 :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval = 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
|--
  (store_term t (term_subst_v (den_str) (src_str) (trm)) )
).

Definition subst_var_return_wit_6_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval = 0)),
  (store_string y qvar )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_3 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z))  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermVar (var)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_4_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_4 := subst_var_partial_solve_wit_4_pure -> subst_var_partial_solve_wit_4_aux.

Definition subst_var_partial_solve_wit_5 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string src src_str )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
.

Definition subst_var_partial_solve_wit_6 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_7 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_8_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
.

Definition subst_var_partial_solve_wit_9 := subst_var_partial_solve_wit_9_pure -> subst_var_partial_solve_wit_9_aux.

Definition subst_var_partial_solve_wit_10 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_11 :=
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 <> (termtypeID (trm)))) (PreH10 : (3 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_string den den_str )
.

Definition subst_var_partial_solve_wit_12_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_str: (@list Z)) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
.

Definition subst_var_partial_solve_wit_12 := subst_var_partial_solve_wit_12_pure -> subst_var_partial_solve_wit_12_aux.

Definition subst_var_which_implies_wit_1 :=
(
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
) \/
(
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
.

Definition subst_var_which_implies_wit_2 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 0)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (var: (@list Z)) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
).

Definition subst_var_which_implies_wit_3 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 1)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (con: Z)  (typ: const_type) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermConst (typ) (con))) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
) \/
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 1)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (con: Z)  (typ: const_type) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermConst (typ) (con))) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
).

Definition subst_var_which_implies_wit_4 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 2)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (lt: term)  (rt: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
).

Definition subst_var_which_implies_wit_5 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 3)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (qt: quant_type)  (qvar: (@list Z))  (qterm: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
).

(*----- Function subst_term -----*)

Definition subst_term_safety_wit_1 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_2_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval = (list_Z_cmp (var) (src_str)))) (PreH5 : (t <> 0)) (PreH6 : (trm = (TermVar (var)))) (PreH7 : (t <> 0)) (PreH8 : (den <> 0)) (PreH9 : (src <> 0)) (PreH10 : (t <> 0)) (PreH11 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
.

Definition subst_term_return_wit_3 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermConst (typ) (con)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
  **  (store_string src src_str )
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
  **  (store_string src src_str )
) \/
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (con <= INT_MAX)) (PreH2 : ((ctID (typ)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) <= INT_MAX)) (PreH4 : (con >= INT_MIN)) (PreH5 : ((ctID (typ)) >= INT_MIN)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : (t <> 0)) (PreH8 : (trm = (TermConst (typ) (con)))) (PreH9 : (t <> 0)) (PreH10 : (den <> 0)) (PreH11 : (src <> 0)) (PreH12 : (t <> 0)) (PreH13 : (0 <> (termtypeID (trm)))) (PreH14 : (1 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_3_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (con: Z) (typ: const_type)  (PreH1 : (con <= INT_MAX)) (PreH2 : ((ctID (typ)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) <= INT_MAX)) (PreH4 : (con >= INT_MIN)) (PreH5 : ((ctID (typ)) >= INT_MIN)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : (t <> 0)) (PreH8 : (trm = (TermConst (typ) (con)))) (PreH9 : (t <> 0)) (PreH10 : (den <> 0)) (PreH11 : (src <> 0)) (PreH12 : (t <> 0)) (PreH13 : (0 <> (termtypeID (trm)))) (PreH14 : (1 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> retval_2)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_4_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (lt: term) (rt: term) (retval: Z) (retval_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 <> (termtypeID (trm)))) (PreH10 : (1 <> (termtypeID (trm)))) (PreH11 : (2 = (termtypeID (trm)))),
  (store_term retval_2 (term_subst_t (den_term) (src_str) (rt)) )
  **  (store_term den den_term )
  **  (store_term retval (term_subst_t (den_term) (src_str) (lt)) )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> retval_2)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval_2)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_5_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z) (retval_2: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval <> 0)),
  (store_term retval_2 (term_subst_t (den_term) (src_str) (qterm)) )
  **  (store_term den den_term )
  **  (store_string y qvar )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval_2)
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
.

Definition subst_term_return_wit_6 :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval = 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_term den den_term )
|--
  (store_term t (term_subst_t (den_term) (src_str) (trm)) )
  **  (store_term den den_term )
).

Definition subst_term_return_wit_6_split_goal_spatial :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH6 : (t <> 0)) (PreH7 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (t <> 0)) (PreH9 : (den <> 0)) (PreH10 : (src <> 0)) (PreH11 : (t <> 0)) (PreH12 : (0 <> (termtypeID (trm)))) (PreH13 : (1 <> (termtypeID (trm)))) (PreH14 : (2 <> (termtypeID (trm)))) (PreH15 : (3 = (termtypeID (trm)))) (PreH16 : (retval = 0)),
  (store_string y qvar )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_3 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z))  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermVar (var)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_4 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (var: (@list Z)) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (list_Z_cmp (var) (src_str)))) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))) (PreH5 : (t <> 0)) (PreH6 : (den <> 0)) (PreH7 : (src <> 0)) (PreH8 : (t <> 0)) (PreH9 : (0 = (termtypeID (trm)))),
  (store_string y var )
  **  (store_string src src_str )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_8 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_9_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (lt: term) (rt: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 = (termtypeID (trm)))),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> retval)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
.

Definition subst_term_partial_solve_wit_10 := subst_term_partial_solve_wit_10_pure -> subst_term_partial_solve_wit_10_aux.

Definition subst_term_partial_solve_wit_11 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (den <> 0)) (PreH3 : (src <> 0)) (PreH4 : (t <> 0)) (PreH5 : (0 <> (termtypeID (trm)))) (PreH6 : (1 <> (termtypeID (trm)))) (PreH7 : (2 <> (termtypeID (trm)))) (PreH8 : (3 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
  **  (store_string src src_str )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_12 :=
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH3 : (t <> 0)) (PreH4 : (den <> 0)) (PreH5 : (src <> 0)) (PreH6 : (t <> 0)) (PreH7 : (0 <> (termtypeID (trm)))) (PreH8 : (1 <> (termtypeID (trm)))) (PreH9 : (2 <> (termtypeID (trm)))) (PreH10 : (3 = (termtypeID (trm)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  (store_term den den_term )
.

Definition subst_term_partial_solve_wit_13_pure :=
(
forall (trm: term) (src_str: (@list Z)) (den_term: term) (den: Z) (src: Z) (t: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (retval = (list_Z_cmp (qvar) (src_str)))) (PreH2 : (t <> 0)) (PreH3 : (trm = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (t <> 0)) (PreH5 : (den <> 0)) (PreH6 : (src <> 0)) (PreH7 : (t <> 0)) (PreH8 : (0 <> (termtypeID (trm)))) (PreH9 : (1 <> (termtypeID (trm)))) (PreH10 : (2 <> (termtypeID (trm)))) (PreH11 : (3 = (termtypeID (trm)))) (PreH12 : (retval <> 0)),
  (store_string y qvar )
  **  (store_string src src_str )
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
.

Definition subst_term_partial_solve_wit_13 := subst_term_partial_solve_wit_13_pure -> subst_term_partial_solve_wit_13_aux.

Definition subst_term_which_implies_wit_1 :=
(
forall (trm: term) (den_term: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
) \/
(
forall (trm: term) (den_term: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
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
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
.

Definition subst_term_which_implies_wit_2 :=
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 0)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (var: (@list Z)) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermVar (var))) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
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
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
).

Definition subst_term_which_implies_wit_3 :=
(
forall (trm: term) (den_term: term) (y: Z) (var: (@list Z)) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : (trm = (TermVar (var)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
|--
  (store_term t trm )
) \/
(
forall (trm: term) (den_term: term) (y: Z) (var: (@list Z)) (t: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
|--
  (store_term t trm )
).

Definition subst_term_which_implies_wit_3_split_goal_spatial :=
forall (trm: term) (den_term: term) (y: Z) (var: (@list Z)) (t: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : (t <> 0)) (PreH4 : (trm = (TermVar (var)))),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Var")) # Ptr  |-> y)
  **  (store_string y var )
|--
  (store_term t trm )
.

Definition subst_term_which_implies_wit_4 :=
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 1)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (con: Z)  (typ: const_type) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermConst (typ) (con))) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
) \/
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 1)) (PreH2 : (t <> 0)),
  (store_term' t trm )
|--
  EX (con: Z)  (typ: const_type) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermConst (typ) (con))) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (typ)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> con)
).

Definition subst_term_which_implies_wit_5 :=
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 2)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (lt: term)  (rt: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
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
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> z)
  **  (store_term y lt )
  **  (store_term z rt )
).

Definition subst_term_which_implies_wit_6 :=
(
forall (trm: term) (den_term: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 3)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  EX (y: Z)  (z: Z)  (qt: quant_type)  (qvar: (@list Z))  (qterm: term) ,
  “ (t <> 0) ”
  &&  “ (trm = (TermQuant (qt) (qvar) (qterm))) ”
  &&  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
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
