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
Definition implementation : naive_C_Rules.Spec ([ * struct "term";  * struct "var_sub_list";  * struct "term"],  * struct "solve_res")%ctype :=
  fun F =>
ALL (t: term),
ALL (l: (@list var_sub)),
ALL (g: term),
ALL (X: (solve_res -> (unit -> Prop))),
HoareFun ([ * struct "term";  * struct "var_sub_list";  * struct "term"],  * struct "solve_res")%ctype
  (fun '((_ as thm), ((_ as lis), (_ as goal))) =>
  (“ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  (store_term thm t )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )))
  (fun '((_ as thm), ((_ as lis), (_ as goal))) retval =>
  (EX (sr: solve_res)  (t_2: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_2 )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval sr )))
  F.
End thm_apply.
Module check_list_gen.
Definition low_level_spec_aux : naive_C_Rules.Spec ([ * struct "term";  * struct "term"],  * struct "term_list")%ctype :=
  fun F =>
ALL B : Type,
ALL (theo: term),
ALL (targ: term),
ALL (c: ((term * (@list term)) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "term";  * struct "term"],  * struct "term_list")%ctype
  (fun '((_ as thm), (_ as target)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) B) ((check_rel (theo) (targ))) (c)) X ) ”
  &&  (store_term thm theo )
  **  (store_term target targ )))
  (fun '((_ as thm), (_ as target)) retval =>
  (EX (t: term)  (l: (@list term)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (term * (@list term)) (@ StateRelMonad.M  unit B)) (c) ((makepair (t) (l)))) X ) ”
  &&  (store_term target targ )
  **  (sll_term_list retval l )))
  F.
Definition low_level_spec : naive_C_Rules.Spec ([ * struct "term";  * struct "term"],  * struct "term_list")%ctype :=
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
Definition implementation : Assertion :=
  func_ptr_spec ( &( "thm_apply" ) ) Specs.thm_apply.implementation.
End thm_apply.
Module check_list_gen.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "check_list_gen" ) ) Specs.check_list_gen.low_level_spec_aux.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "check_list_gen" ) ) Specs.check_list_gen.low_level_spec.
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

(*----- Function sub_thm -----*)

Definition sub_thm_safety_wit_1 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) ,
  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  (store_term thm t )
  **  (sll_var_sub_list lis l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sub_thm_safety_wit_2 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z)  (PreH1 : (thm <> 0)) (PreH2 : (l = ((@cons var_sub) (vs) (l0)))) (PreH3 : (lis <> 0)),
  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition sub_thm_safety_wit_3 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z)  (PreH1 : ((termtypeID (t)) <> 3)) (PreH2 : (thm <> 0)) (PreH3 : (l = ((@cons var_sub) (vs) (l0)))) (PreH4 : (lis <> 0)),
  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sub_thm_return_wit_1 :=
(
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z)  (PreH1 : ((termtypeID (t)) <> 3)) (PreH2 : (thm <> 0)) (PreH3 : (l = ((@cons var_sub) (vs) (l0)))) (PreH4 : (lis <> 0)),
  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm 0 t l )
) \/
(
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z)  (PreH1 : ((termtypeID (t)) <= INT_MAX)) (PreH2 : ((termtypeID (t)) >= INT_MIN)) (PreH3 : ((termtypeID (t)) <> 3)) (PreH4 : (thm <> 0)) (PreH5 : (l = ((@cons var_sub) (vs) (l0)))) (PreH6 : (lis <> 0)),
  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm 0 t l )
).

Definition sub_thm_return_wit_1_split_goal_spatial :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z)  (PreH1 : ((termtypeID (t)) <= INT_MAX)) (PreH2 : ((termtypeID (t)) >= INT_MIN)) (PreH3 : ((termtypeID (t)) <> 3)) (PreH4 : (thm <> 0)) (PreH5 : (l = ((@cons var_sub) (vs) (l0)))) (PreH6 : (lis <> 0)),
  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm 0 t l )
.

Definition sub_thm_return_wit_2 :=
(
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z) (retval_2: Z)  (PreH1 : (thm <> 0)) (PreH2 : (lis_cur <> 0)) (PreH3 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (vs = (VarSub (sv) (st)))) (PreH5 : ((termtypeID (t)) = 3)) (PreH6 : (thm <> 0)) (PreH7 : (l = ((@cons var_sub) (vs) (l0)))) (PreH8 : (lis <> 0)),
  (sll_var_sub_list lis_next l0 )
  **  (store_sub_thm_res retval retval_2 (term_subst_t (st) (sv) (qterm)) l0 )
  **  (store_term sz st )
  **  (store_string sy sv )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval)
  **  (store_string y qvar )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval_2 t l )
) \/
(
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z) (retval_2: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (t)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (t)) >= INT_MIN)) (PreH5 : (thm <> 0)) (PreH6 : (lis_cur <> 0)) (PreH7 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (vs = (VarSub (sv) (st)))) (PreH9 : ((termtypeID (t)) = 3)) (PreH10 : (thm <> 0)) (PreH11 : (l = ((@cons var_sub) (vs) (l0)))) (PreH12 : (lis <> 0)),
  (sll_var_sub_list lis_next l0 )
  **  (store_sub_thm_res retval retval_2 (term_subst_t (st) (sv) (qterm)) l0 )
  **  (store_term sz st )
  **  (store_string sy sv )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval)
  **  (store_string y qvar )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval_2 t l )
).

Definition sub_thm_return_wit_2_split_goal_spatial :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z) (retval_2: Z)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (t)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (t)) >= INT_MIN)) (PreH5 : (thm <> 0)) (PreH6 : (lis_cur <> 0)) (PreH7 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (vs = (VarSub (sv) (st)))) (PreH9 : ((termtypeID (t)) = 3)) (PreH10 : (thm <> 0)) (PreH11 : (l = ((@cons var_sub) (vs) (l0)))) (PreH12 : (lis <> 0)),
  (sll_var_sub_list lis_next l0 )
  **  (store_sub_thm_res retval retval_2 (term_subst_t (st) (sv) (qterm)) l0 )
  **  (store_term sz st )
  **  (store_string sy sv )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval)
  **  (store_string y qvar )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval_2 t l )
.

Definition sub_thm_return_wit_3 :=
(
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z)  (PreH1 : (lis = 0)),
  (store_term thm t )
  **  (sll_var_sub_list lis l )
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm thm t l )
) \/
(
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z)  (PreH1 : (lis = 0)),
  (store_term thm t )
  **  (sll_var_sub_list lis l )
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm thm t l )
).

Definition sub_thm_return_wit_3_split_goal_spatial :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z)  (PreH1 : (lis = 0)),
  (store_term thm t )
  **  (sll_var_sub_list lis l )
|--
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm thm t l )
.

Definition sub_thm_partial_solve_wit_1 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z)  (PreH1 : (lis <> 0)),
  (store_term thm t )
  **  (sll_var_sub_list lis l )
|--
  “ (lis <> 0) ”
  &&  “ (lis <> 0) ”
  &&  (store_term thm t )
  **  (sll_var_sub_list lis l )
.

Definition sub_thm_partial_solve_wit_2 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z)  (PreH1 : ((termtypeID (t)) = 3)) (PreH2 : (thm <> 0)) (PreH3 : (l = ((@cons var_sub) (vs) (l0)))) (PreH4 : (lis <> 0)),
  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ ((termtypeID (t)) = 3) ”
  &&  “ (thm <> 0) ”
  &&  “ ((termtypeID (t)) = 3) ”
  &&  “ (thm <> 0) ”
  &&  “ (l = ((@cons var_sub) (vs) (l0))) ”
  &&  “ (lis <> 0) ”
  &&  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
.

Definition sub_thm_partial_solve_wit_3_pure :=
(
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : (thm <> 0)) (PreH2 : (lis_cur <> 0)) (PreH3 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (vs = (VarSub (sv) (st)))) (PreH5 : ((termtypeID (t)) = 3)) (PreH6 : (thm <> 0)) (PreH7 : (l = ((@cons var_sub) (vs) (l0)))) (PreH8 : (lis <> 0)),
  ((( &( "den" ) )) # Ptr  |-> sz)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  (store_string sy sv )
  **  (store_term sz st )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (z <> 0) ”
  &&  “ (sy <> 0) ”
  &&  “ (sz <> 0) ”
) \/
(
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (t)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (t)) >= INT_MIN)) (PreH5 : (thm <> 0)) (PreH6 : (lis_cur <> 0)) (PreH7 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (vs = (VarSub (sv) (st)))) (PreH9 : ((termtypeID (t)) = 3)) (PreH10 : (thm <> 0)) (PreH11 : (l = ((@cons var_sub) (vs) (l0)))) (PreH12 : (lis <> 0)),
  ((( &( "den" ) )) # Ptr  |-> sz)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  (store_string sy sv )
  **  (store_term sz st )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (sz <> 0) ”
  &&  “ (sy <> 0) ”
  &&  “ (z <> 0) ”
).

Definition sub_thm_partial_solve_wit_3_pure_split_goal_1 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (t)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (t)) >= INT_MIN)) (PreH5 : (thm <> 0)) (PreH6 : (lis_cur <> 0)) (PreH7 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (vs = (VarSub (sv) (st)))) (PreH9 : ((termtypeID (t)) = 3)) (PreH10 : (thm <> 0)) (PreH11 : (l = ((@cons var_sub) (vs) (l0)))) (PreH12 : (lis <> 0)),
  ((( &( "den" ) )) # Ptr  |-> sz)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  (store_string sy sv )
  **  (store_term sz st )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (sz <> 0) ”
.

Definition sub_thm_partial_solve_wit_3_pure_split_goal_2 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (t)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (t)) >= INT_MIN)) (PreH5 : (thm <> 0)) (PreH6 : (lis_cur <> 0)) (PreH7 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (vs = (VarSub (sv) (st)))) (PreH9 : ((termtypeID (t)) = 3)) (PreH10 : (thm <> 0)) (PreH11 : (l = ((@cons var_sub) (vs) (l0)))) (PreH12 : (lis <> 0)),
  ((( &( "den" ) )) # Ptr  |-> sz)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  (store_string sy sv )
  **  (store_term sz st )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (sy <> 0) ”
.

Definition sub_thm_partial_solve_wit_3_pure_split_goal_3 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : ((qtID (qt)) <= INT_MAX)) (PreH2 : ((termtypeID (t)) <= INT_MAX)) (PreH3 : ((qtID (qt)) >= INT_MIN)) (PreH4 : ((termtypeID (t)) >= INT_MIN)) (PreH5 : (thm <> 0)) (PreH6 : (lis_cur <> 0)) (PreH7 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH8 : (vs = (VarSub (sv) (st)))) (PreH9 : ((termtypeID (t)) = 3)) (PreH10 : (thm <> 0)) (PreH11 : (l = ((@cons var_sub) (vs) (l0)))) (PreH12 : (lis <> 0)),
  ((( &( "den" ) )) # Ptr  |-> sz)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  (store_string sy sv )
  **  (store_term sz st )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (z <> 0) ”
.

Definition sub_thm_partial_solve_wit_3_aux :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (z: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term)  (PreH1 : (thm <> 0)) (PreH2 : (lis_cur <> 0)) (PreH3 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (vs = (VarSub (sv) (st)))) (PreH5 : ((termtypeID (t)) = 3)) (PreH6 : (thm <> 0)) (PreH7 : (l = ((@cons var_sub) (vs) (l0)))) (PreH8 : (lis <> 0)),
  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  (store_string sy sv )
  **  (store_term sz st )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (sz <> 0) ”
  &&  “ (sy <> 0) ”
  &&  “ (z <> 0) ”
  &&  “ (thm <> 0) ”
  &&  “ (lis_cur <> 0) ”
  &&  “ (t = (TermQuant (qt) (qvar) (qterm))) ”
  &&  “ (vs = (VarSub (sv) (st))) ”
  &&  “ ((termtypeID (t)) = 3) ”
  &&  “ (thm <> 0) ”
  &&  “ (l = ((@cons var_sub) (vs) (l0))) ”
  &&  “ (lis <> 0) ”
  &&  (store_term z qterm )
  **  (store_string sy sv )
  **  (store_term sz st )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
.

Definition sub_thm_partial_solve_wit_3 := sub_thm_partial_solve_wit_3_pure -> sub_thm_partial_solve_wit_3_aux.

Definition sub_thm_partial_solve_wit_4 :=
forall (t: term) (l: (@list var_sub)) (thm: Z) (lis: Z) (vs: var_sub) (l0: (@list var_sub)) (lis_cur: Z) (lis_next: Z) (sv: (@list Z)) (st: term) (sy: Z) (sz: Z) (y: Z) (qt: quant_type) (qvar: (@list Z)) (qterm: term) (retval: Z)  (PreH1 : (thm <> 0)) (PreH2 : (lis_cur <> 0)) (PreH3 : (t = (TermQuant (qt) (qvar) (qterm)))) (PreH4 : (vs = (VarSub (sv) (st)))) (PreH5 : ((termtypeID (t)) = 3)) (PreH6 : (thm <> 0)) (PreH7 : (l = ((@cons var_sub) (vs) (l0)))) (PreH8 : (lis <> 0)),
  (store_term retval (term_subst_t (st) (sv) (qterm)) )
  **  (store_term sz st )
  **  (store_string sy sv )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval)
  **  (store_string y qvar )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
|--
  “ (thm <> 0) ”
  &&  “ (lis_cur <> 0) ”
  &&  “ (t = (TermQuant (qt) (qvar) (qterm))) ”
  &&  “ (vs = (VarSub (sv) (st))) ”
  &&  “ ((termtypeID (t)) = 3) ”
  &&  “ (thm <> 0) ”
  &&  “ (l = ((@cons var_sub) (vs) (l0))) ”
  &&  “ (lis <> 0) ”
  &&  (store_term retval (term_subst_t (st) (sv) (qterm)) )
  **  (sll_var_sub_list lis_next l0 )
  **  (store_term sz st )
  **  (store_string sy sv )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> retval)
  **  (store_string y qvar )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
.

Definition sub_thm_which_implies_wit_1 :=
(
forall (t: term) (l: (@list var_sub)) (lis: Z) (thm: Z)  (PreH1 : (lis <> 0)),
  (store_term thm t )
  **  (sll_var_sub_list lis l )
|--
  EX (vs: var_sub)  (l0: (@list var_sub))  (lis_cur: Z)  (lis_next: Z) ,
  “ (thm <> 0) ”
  &&  “ (l = ((@cons var_sub) (vs) (l0))) ”
  &&  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
) \/
(
forall (t: term) (l: (@list var_sub)) (lis: Z) (thm: Z)  (PreH1 : (lis <> 0)),
  (store_term thm t )
  **  (sll_var_sub_list lis l )
|--
  EX (vs: var_sub)  (l0: (@list var_sub))  (lis_cur: Z)  (lis_next: Z) ,
  “ (thm <> 0) ”
  &&  “ (l = ((@cons var_sub) (vs) (l0))) ”
  &&  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
  **  ((&((lis)  # "var_sub_list" ->ₛ "next")) # Ptr  |-> lis_next)
  **  (sll_var_sub_list lis_next l0 )
).

Definition sub_thm_which_implies_wit_2 :=
(
forall (t: term) (vs: var_sub) (thm: Z) (lis: Z) (lis_cur: Z)  (PreH1 : ((termtypeID (t)) = 3)) (PreH2 : (thm <> 0)),
  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  (store_term' thm t )
  **  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  (store_var_sub lis_cur vs )
|--
  EX (sv: (@list Z))  (st: term)  (sy: Z)  (sz: Z)  (y: Z)  (z: Z)  (qt: quant_type)  (qvar: (@list Z))  (qterm: term) ,
  “ (thm <> 0) ”
  &&  “ (lis_cur <> 0) ”
  &&  “ (t = (TermQuant (qt) (qvar) (qterm))) ”
  &&  “ (vs = (VarSub (sv) (st))) ”
  &&  ((&((lis)  # "var_sub_list" ->ₛ "cur")) # Ptr  |-> lis_cur)
  **  ((&((thm)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (t)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_string y qvar )
  **  (store_term z qterm )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  (store_string sy sv )
  **  (store_term sz st )
) \/
(
forall (t: term) (vs: var_sub) (thm: Z) (lis_cur: Z)  (PreH1 : ((termtypeID (t)) = 3)) (PreH2 : (thm <> 0)),
  (store_term' thm t )
  **  (store_var_sub lis_cur vs )
|--
  EX (sv: (@list Z))  (st: term)  (sy: Z)  (sz: Z)  (y: Z)  (z: Z)  (qt: quant_type)  (qvar: (@list Z))  (qterm: term) ,
  “ (valid_string sv ) ”
  &&  “ (valid_string qvar ) ”
  &&  “ (thm <> 0) ”
  &&  “ (lis_cur <> 0) ”
  &&  “ (t = (TermQuant (qt) (qvar) (qterm))) ”
  &&  “ (vs = (VarSub (sv) (st))) ”
  &&  (CharArray.full sy ((string_length (sv)) + 1 ) (c_string (sv)) )
  **  (CharArray.full y ((string_length (qvar)) + 1 ) (c_string (qvar)) )
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "type")) # Int  |-> (qtID (qt)))
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "var")) # Ptr  |-> y)
  **  ((&((thm)  # "term" ->ₛ "content" .ₛ "Quant" .ₛ "body")) # Ptr  |-> z)
  **  (store_term z qterm )
  **  ((&((lis_cur)  # "var_sub" ->ₛ "var")) # Ptr  |-> sy)
  **  ((&((lis_cur)  # "var_sub" ->ₛ "sub_term")) # Ptr  |-> sz)
  **  (store_term sz st )
).

(*----- Function separate_imply -----*)

Definition separate_imply_safety_wit_1 :=
forall (trm: term) (t: Z)  (PreH1 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition separate_imply_safety_wit_2 :=
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) <> 2)) (PreH2 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition separate_imply_safety_wit_3 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z)  (PreH1 : (v <> 0)) (PreH2 : (trm = (TermApply (lt) (rt)))) (PreH3 : ((termtypeID (trm)) = 2)) (PreH4 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition separate_imply_safety_wit_4 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z)  (PreH1 : ((termtypeID (lt)) <> 2)) (PreH2 : (v <> 0)) (PreH3 : (trm = (TermApply (lt) (rt)))) (PreH4 : ((termtypeID (trm)) = 2)) (PreH5 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition separate_imply_safety_wit_5 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z)  (PreH1 : (v_3 <> 0)) (PreH2 : (lt = (TermApply (ll) (lr)))) (PreH3 : ((termtypeID (lt)) = 2)) (PreH4 : (v <> 0)) (PreH5 : (trm = (TermApply (lt) (rt)))) (PreH6 : ((termtypeID (trm)) = 2)) (PreH7 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v_3 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition separate_imply_safety_wit_6 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z)  (PreH1 : ((termtypeID (ll)) <> 1)) (PreH2 : (v_3 <> 0)) (PreH3 : (lt = (TermApply (ll) (lr)))) (PreH4 : ((termtypeID (lt)) = 2)) (PreH5 : (v <> 0)) (PreH6 : (trm = (TermApply (lt) (rt)))) (PreH7 : ((termtypeID (trm)) = 2)) (PreH8 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v_3 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition separate_imply_safety_wit_7 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z)  (PreH1 : (ll = (TermConst (llctype) (llcctnt)))) (PreH2 : ((termtypeID (ll)) = 1)) (PreH3 : (v_3 <> 0)) (PreH4 : (lt = (TermApply (ll) (lr)))) (PreH5 : ((termtypeID (lt)) = 2)) (PreH6 : (v <> 0)) (PreH7 : (trm = (TermApply (lt) (rt)))) (PreH8 : ((termtypeID (trm)) = 2)) (PreH9 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition separate_imply_safety_wit_8 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z)  (PreH1 : ((ctID (llctype)) <> 7)) (PreH2 : (ll = (TermConst (llctype) (llcctnt)))) (PreH3 : ((termtypeID (ll)) = 1)) (PreH4 : (v_3 <> 0)) (PreH5 : (lt = (TermApply (ll) (lr)))) (PreH6 : ((termtypeID (lt)) = 2)) (PreH7 : (v <> 0)) (PreH8 : (trm = (TermApply (lt) (rt)))) (PreH9 : ((termtypeID (trm)) = 2)) (PreH10 : (t <> 0)),
  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition separate_imply_return_wit_1 :=
(
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z) (retval: Z) (t1': Z) (t2': Z)  (PreH1 : ((ctID (llctype)) = 7)) (PreH2 : (ll = (TermConst (llctype) (llcctnt)))) (PreH3 : ((termtypeID (ll)) = 1)) (PreH4 : (v_3 <> 0)) (PreH5 : (lt = (TermApply (ll) (lr)))) (PreH6 : ((termtypeID (lt)) = 2)) (PreH7 : (v <> 0)) (PreH8 : (trm = (TermApply (lt) (rt)))) (PreH9 : ((termtypeID (trm)) = 2)) (PreH10 : (t <> 0)),
  (store_term v_4 lr )
  **  (store_term v_2 rt )
  **  (store_ImplyProp retval t1' t2' lr rt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res retval (sep_impl (trm)) )
  **  (store_term t trm )
) \/
(
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z) (retval: Z) (t1': Z) (t2': Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (lt)) <= INT_MAX)) (PreH3 : ((termtypeID (ll)) <= INT_MAX)) (PreH4 : (llcctnt <= INT_MAX)) (PreH5 : ((ctID (llctype)) <= INT_MAX)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : ((termtypeID (lt)) >= INT_MIN)) (PreH8 : ((termtypeID (ll)) >= INT_MIN)) (PreH9 : (llcctnt >= INT_MIN)) (PreH10 : ((ctID (llctype)) >= INT_MIN)) (PreH11 : ((ctID (llctype)) = 7)) (PreH12 : (ll = (TermConst (llctype) (llcctnt)))) (PreH13 : ((termtypeID (ll)) = 1)) (PreH14 : (v_3 <> 0)) (PreH15 : (lt = (TermApply (ll) (lr)))) (PreH16 : ((termtypeID (lt)) = 2)) (PreH17 : (v <> 0)) (PreH18 : (trm = (TermApply (lt) (rt)))) (PreH19 : ((termtypeID (trm)) = 2)) (PreH20 : (t <> 0)),
  (store_term v_4 lr )
  **  (store_term v_2 rt )
  **  (store_ImplyProp retval t1' t2' lr rt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res retval (sep_impl (trm)) )
  **  (store_term t trm )
).

Definition separate_imply_return_wit_1_split_goal_spatial :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z) (retval: Z) (t1': Z) (t2': Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (lt)) <= INT_MAX)) (PreH3 : ((termtypeID (ll)) <= INT_MAX)) (PreH4 : (llcctnt <= INT_MAX)) (PreH5 : ((ctID (llctype)) <= INT_MAX)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : ((termtypeID (lt)) >= INT_MIN)) (PreH8 : ((termtypeID (ll)) >= INT_MIN)) (PreH9 : (llcctnt >= INT_MIN)) (PreH10 : ((ctID (llctype)) >= INT_MIN)) (PreH11 : ((ctID (llctype)) = 7)) (PreH12 : (ll = (TermConst (llctype) (llcctnt)))) (PreH13 : ((termtypeID (ll)) = 1)) (PreH14 : (v_3 <> 0)) (PreH15 : (lt = (TermApply (ll) (lr)))) (PreH16 : ((termtypeID (lt)) = 2)) (PreH17 : (v <> 0)) (PreH18 : (trm = (TermApply (lt) (rt)))) (PreH19 : ((termtypeID (trm)) = 2)) (PreH20 : (t <> 0)),
  (store_term v_4 lr )
  **  (store_term v_2 rt )
  **  (store_ImplyProp retval t1' t2' lr rt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res retval (sep_impl (trm)) )
  **  (store_term t trm )
.

Definition separate_imply_return_wit_2 :=
(
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z)  (PreH1 : ((ctID (llctype)) <> 7)) (PreH2 : (ll = (TermConst (llctype) (llcctnt)))) (PreH3 : ((termtypeID (ll)) = 1)) (PreH4 : (v_3 <> 0)) (PreH5 : (lt = (TermApply (ll) (lr)))) (PreH6 : ((termtypeID (lt)) = 2)) (PreH7 : (v <> 0)) (PreH8 : (trm = (TermApply (lt) (rt)))) (PreH9 : ((termtypeID (trm)) = 2)) (PreH10 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
) \/
(
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (lt)) <= INT_MAX)) (PreH3 : ((termtypeID (ll)) <= INT_MAX)) (PreH4 : (llcctnt <= INT_MAX)) (PreH5 : ((ctID (llctype)) <= INT_MAX)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : ((termtypeID (lt)) >= INT_MIN)) (PreH8 : ((termtypeID (ll)) >= INT_MIN)) (PreH9 : (llcctnt >= INT_MIN)) (PreH10 : ((ctID (llctype)) >= INT_MIN)) (PreH11 : ((ctID (llctype)) <> 7)) (PreH12 : (ll = (TermConst (llctype) (llcctnt)))) (PreH13 : ((termtypeID (ll)) = 1)) (PreH14 : (v_3 <> 0)) (PreH15 : (lt = (TermApply (ll) (lr)))) (PreH16 : ((termtypeID (lt)) = 2)) (PreH17 : (v <> 0)) (PreH18 : (trm = (TermApply (lt) (rt)))) (PreH19 : ((termtypeID (trm)) = 2)) (PreH20 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
).

Definition separate_imply_return_wit_2_split_goal_spatial :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (lt)) <= INT_MAX)) (PreH3 : ((termtypeID (ll)) <= INT_MAX)) (PreH4 : (llcctnt <= INT_MAX)) (PreH5 : ((ctID (llctype)) <= INT_MAX)) (PreH6 : ((termtypeID (trm)) >= INT_MIN)) (PreH7 : ((termtypeID (lt)) >= INT_MIN)) (PreH8 : ((termtypeID (ll)) >= INT_MIN)) (PreH9 : (llcctnt >= INT_MIN)) (PreH10 : ((ctID (llctype)) >= INT_MIN)) (PreH11 : ((ctID (llctype)) <> 7)) (PreH12 : (ll = (TermConst (llctype) (llcctnt)))) (PreH13 : ((termtypeID (ll)) = 1)) (PreH14 : (v_3 <> 0)) (PreH15 : (lt = (TermApply (ll) (lr)))) (PreH16 : ((termtypeID (lt)) = 2)) (PreH17 : (v <> 0)) (PreH18 : (trm = (TermApply (lt) (rt)))) (PreH19 : ((termtypeID (trm)) = 2)) (PreH20 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
.

Definition separate_imply_return_wit_3 :=
(
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z)  (PreH1 : ((termtypeID (ll)) <> 1)) (PreH2 : (v_3 <> 0)) (PreH3 : (lt = (TermApply (ll) (lr)))) (PreH4 : ((termtypeID (lt)) = 2)) (PreH5 : (v <> 0)) (PreH6 : (trm = (TermApply (lt) (rt)))) (PreH7 : ((termtypeID (trm)) = 2)) (PreH8 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v_3 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
) \/
(
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (lt)) <= INT_MAX)) (PreH3 : ((termtypeID (ll)) <= INT_MAX)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : ((termtypeID (lt)) >= INT_MIN)) (PreH6 : ((termtypeID (ll)) >= INT_MIN)) (PreH7 : ((termtypeID (ll)) <> 1)) (PreH8 : (v_3 <> 0)) (PreH9 : (lt = (TermApply (ll) (lr)))) (PreH10 : ((termtypeID (lt)) = 2)) (PreH11 : (v <> 0)) (PreH12 : (trm = (TermApply (lt) (rt)))) (PreH13 : ((termtypeID (trm)) = 2)) (PreH14 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v_3 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
).

Definition separate_imply_return_wit_3_split_goal_spatial :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (lt)) <= INT_MAX)) (PreH3 : ((termtypeID (ll)) <= INT_MAX)) (PreH4 : ((termtypeID (trm)) >= INT_MIN)) (PreH5 : ((termtypeID (lt)) >= INT_MIN)) (PreH6 : ((termtypeID (ll)) >= INT_MIN)) (PreH7 : ((termtypeID (ll)) <> 1)) (PreH8 : (v_3 <> 0)) (PreH9 : (lt = (TermApply (ll) (lr)))) (PreH10 : ((termtypeID (lt)) = 2)) (PreH11 : (v <> 0)) (PreH12 : (trm = (TermApply (lt) (rt)))) (PreH13 : ((termtypeID (trm)) = 2)) (PreH14 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v_3 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
.

Definition separate_imply_return_wit_4 :=
(
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z)  (PreH1 : ((termtypeID (lt)) <> 2)) (PreH2 : (v <> 0)) (PreH3 : (trm = (TermApply (lt) (rt)))) (PreH4 : ((termtypeID (trm)) = 2)) (PreH5 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
) \/
(
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (lt)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) >= INT_MIN)) (PreH4 : ((termtypeID (lt)) >= INT_MIN)) (PreH5 : ((termtypeID (lt)) <> 2)) (PreH6 : (v <> 0)) (PreH7 : (trm = (TermApply (lt) (rt)))) (PreH8 : ((termtypeID (trm)) = 2)) (PreH9 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
).

Definition separate_imply_return_wit_4_split_goal_spatial :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (lt)) <= INT_MAX)) (PreH3 : ((termtypeID (trm)) >= INT_MIN)) (PreH4 : ((termtypeID (lt)) >= INT_MIN)) (PreH5 : ((termtypeID (lt)) <> 2)) (PreH6 : (v <> 0)) (PreH7 : (trm = (TermApply (lt) (rt)))) (PreH8 : ((termtypeID (trm)) = 2)) (PreH9 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
.

Definition separate_imply_return_wit_5 :=
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) <> 2)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
) \/
(
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : ((termtypeID (trm)) <> 2)) (PreH4 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
).

Definition separate_imply_return_wit_5_split_goal_spatial :=
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) <= INT_MAX)) (PreH2 : ((termtypeID (trm)) >= INT_MIN)) (PreH3 : ((termtypeID (trm)) <> 2)) (PreH4 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  (store_imply_res 0 (sep_impl (trm)) )
  **  (store_term t trm )
.

Definition separate_imply_partial_solve_wit_1 :=
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  (store_term t trm )
.

Definition separate_imply_partial_solve_wit_2 :=
forall (trm: term) (t: Z)  (PreH1 : ((termtypeID (trm)) = 2)) (PreH2 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
|--
  “ (t <> 0) ”
  &&  “ ((termtypeID (trm)) = 2) ”
  &&  “ ((termtypeID (trm)) = 2) ”
  &&  “ (t <> 0) ”
  &&  (store_term' t trm )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
.

Definition separate_imply_partial_solve_wit_3 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z)  (PreH1 : (trm = (TermApply (lt) (rt)))) (PreH2 : ((termtypeID (trm)) = 2)) (PreH3 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  (store_term v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ ((termtypeID (trm)) = 2) ”
  &&  “ (t <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  (store_term v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
.

Definition separate_imply_partial_solve_wit_4 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z)  (PreH1 : ((termtypeID (lt)) = 2)) (PreH2 : (v <> 0)) (PreH3 : (trm = (TermApply (lt) (rt)))) (PreH4 : ((termtypeID (trm)) = 2)) (PreH5 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (v <> 0) ”
  &&  “ ((termtypeID (lt)) = 2) ”
  &&  “ ((termtypeID (lt)) = 2) ”
  &&  “ (v <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ ((termtypeID (trm)) = 2) ”
  &&  “ (t <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  (store_term' v lt )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
.

Definition separate_imply_partial_solve_wit_5 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z)  (PreH1 : (lt = (TermApply (ll) (lr)))) (PreH2 : ((termtypeID (lt)) = 2)) (PreH3 : (v <> 0)) (PreH4 : (trm = (TermApply (lt) (rt)))) (PreH5 : ((termtypeID (trm)) = 2)) (PreH6 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  (store_term v_3 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (lt = (TermApply (ll) (lr))) ”
  &&  “ ((termtypeID (lt)) = 2) ”
  &&  “ (v <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ ((termtypeID (trm)) = 2) ”
  &&  “ (t <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  (store_term v_3 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
.

Definition separate_imply_partial_solve_wit_6 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z)  (PreH1 : ((termtypeID (ll)) = 1)) (PreH2 : (v_3 <> 0)) (PreH3 : (lt = (TermApply (ll) (lr)))) (PreH4 : ((termtypeID (lt)) = 2)) (PreH5 : (v <> 0)) (PreH6 : (trm = (TermApply (lt) (rt)))) (PreH7 : ((termtypeID (trm)) = 2)) (PreH8 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v_3 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ (v_3 <> 0) ”
  &&  “ ((termtypeID (ll)) = 1) ”
  &&  “ ((termtypeID (ll)) = 1) ”
  &&  “ (v_3 <> 0) ”
  &&  “ (lt = (TermApply (ll) (lr))) ”
  &&  “ ((termtypeID (lt)) = 2) ”
  &&  “ (v <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ ((termtypeID (trm)) = 2) ”
  &&  “ (t <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  (store_term' v_3 ll )
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
.

Definition separate_imply_partial_solve_wit_7 :=
forall (trm: term) (t: Z) (lt: term) (rt: term) (v: Z) (v_2: Z) (ll: term) (lr: term) (v_3: Z) (v_4: Z) (llctype: const_type) (llcctnt: Z)  (PreH1 : ((ctID (llctype)) = 7)) (PreH2 : (ll = (TermConst (llctype) (llcctnt)))) (PreH3 : ((termtypeID (ll)) = 1)) (PreH4 : (v_3 <> 0)) (PreH5 : (lt = (TermApply (ll) (lr)))) (PreH6 : ((termtypeID (lt)) = 2)) (PreH7 : (v <> 0)) (PreH8 : (trm = (TermApply (lt) (rt)))) (PreH9 : ((termtypeID (trm)) = 2)) (PreH10 : (t <> 0)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  (store_term v_4 lr )
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
|--
  “ ((ctID (llctype)) = 7) ”
  &&  “ (ll = (TermConst (llctype) (llcctnt))) ”
  &&  “ ((termtypeID (ll)) = 1) ”
  &&  “ (v_3 <> 0) ”
  &&  “ (lt = (TermApply (ll) (lr))) ”
  &&  “ ((termtypeID (lt)) = 2) ”
  &&  “ (v <> 0) ”
  &&  “ (trm = (TermApply (lt) (rt))) ”
  &&  “ ((termtypeID (trm)) = 2) ”
  &&  “ (t <> 0) ”
  &&  (store_term v_4 lr )
  **  (store_term v_2 rt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_3)
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_3)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
  **  ((&((v_3)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_4)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
.

Definition separate_imply_which_implies_wit_1 :=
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

Definition separate_imply_which_implies_wit_1_split_goal_1 :=
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  “ (t <> 0) ”
.

Definition separate_imply_which_implies_wit_1_split_goal_spatial :=
forall (trm: term) (t: Z) ,
  (store_term t trm )
|--
  ((&((t)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (trm)))
  **  (store_term' t trm )
.

Definition separate_imply_which_implies_wit_2 :=
(
forall (trm: term) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : ((termtypeID (trm)) = 2)),
  (store_term' t trm )
|--
  EX (lt: term)  (rt: term)  (v: Z)  (v_2: Z) ,
  “ (trm = (TermApply (lt) (rt))) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  (store_term v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
) \/
(
forall (trm: term) (t: Z)  (PreH1 : (t <> 0)) (PreH2 : ((termtypeID (trm)) = 2)),
  (store_term' t trm )
|--
  EX (lt: term)  (rt: term)  (v: Z)  (v_2: Z) ,
  “ (trm = (TermApply (lt) (rt))) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  (store_term v lt )
  **  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_2)
  **  (store_term v_2 rt )
).

Definition separate_imply_which_implies_wit_3 :=
(
forall (trm: term) (lt: term) (t: Z) (v: Z) ,
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  (store_term v lt )
|--
  “ (v <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
) \/
(
forall (trm: term) (lt: term) (v: Z) ,
  (store_term v lt )
|--
  “ (v <> 0) ”
  &&  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
).

Definition separate_imply_which_implies_wit_3_split_goal_1 :=
forall (trm: term) (lt: term) (v: Z) ,
  (store_term v lt )
|--
  “ (v <> 0) ”
.

Definition separate_imply_which_implies_wit_3_split_goal_spatial :=
forall (trm: term) (lt: term) (v: Z) ,
  (store_term v lt )
|--
  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (lt)))
  **  (store_term' v lt )
.

Definition separate_imply_which_implies_wit_4 :=
(
forall (trm: term) (lt: term) (t: Z) (v: Z)  (PreH1 : (v <> 0)) (PreH2 : ((termtypeID (lt)) = 2)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  (store_term' v lt )
|--
  EX (ll: term)  (lr: term)  (v_2: Z)  (v_3: Z) ,
  “ (lt = (TermApply (ll) (lr))) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_term v_2 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_term v_3 lr )
) \/
(
forall (trm: term) (lt: term) (v: Z)  (PreH1 : (v <> 0)) (PreH2 : ((termtypeID (lt)) = 2)),
  (store_term' v lt )
|--
  EX (ll: term)  (lr: term)  (v_2: Z)  (v_3: Z) ,
  “ (lt = (TermApply (ll) (lr))) ”
  &&  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_term v_2 ll )
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "right")) # Ptr  |-> v_3)
  **  (store_term v_3 lr )
).

Definition separate_imply_which_implies_wit_5 :=
(
forall (trm: term) (ll: term) (t: Z) (v: Z) (v_2: Z) ,
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_term v_2 ll )
|--
  “ (v_2 <> 0) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&((v_2)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v_2 ll )
) \/
(
forall (trm: term) (ll: term) (v: Z) ,
  (store_term v ll )
|--
  “ (v <> 0) ”
  &&  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v ll )
).

Definition separate_imply_which_implies_wit_5_split_goal_1 :=
forall (trm: term) (ll: term) (v: Z) ,
  (store_term v ll )
|--
  “ (v <> 0) ”
.

Definition separate_imply_which_implies_wit_5_split_goal_spatial :=
forall (trm: term) (ll: term) (v: Z) ,
  (store_term v ll )
|--
  ((&((v)  # "term" ->ₛ "type")) # Int  |-> (termtypeID (ll)))
  **  (store_term' v ll )
.

Definition separate_imply_which_implies_wit_6 :=
(
forall (trm: term) (ll: term) (t: Z) (v: Z) (v_2: Z)  (PreH1 : (v_2 <> 0)) (PreH2 : ((termtypeID (ll)) = 1)),
  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_2)
  **  (store_term' v_2 ll )
|--
  EX (llctype: const_type)  (llcctnt: Z) ,
  “ (ll = (TermConst (llctype) (llcctnt))) ”
  &&  ((&((t)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v)
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Apply" .ₛ "left")) # Ptr  |-> v_2)
  **  ((&((v_2)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v_2)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
) \/
(
forall (trm: term) (ll: term) (v: Z)  (PreH1 : (v <> 0)) (PreH2 : ((termtypeID (ll)) = 1)),
  (store_term' v ll )
|--
  EX (llctype: const_type)  (llcctnt: Z) ,
  “ (ll = (TermConst (llctype) (llcctnt))) ”
  &&  ((&((v)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "type")) # Int  |-> (ctID (llctype)))
  **  ((&((v)  # "term" ->ₛ "content" .ₛ "Const" .ₛ "content")) # Int  |-> llcctnt)
).

(*----- Function check_list_gen -----*)

Definition check_list_gen_safety_wit_1 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (thm: Z) (target: Z)  (PreH1 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_rel (theo) (targ)) X )),
  ((( &( "check_list" ) )) # Ptr  |->_)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "target" ) )) # Ptr  |-> target)
  **  (store_term thm theo )
  **  (store_term target targ )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_list_gen_safety_wit_2 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (thm: Z) (tail_ptr: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (term_alpha_eqn (t) (targ)))) (PreH3 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_imply_res retval_2 (sep_impl (t)) )
  **  ((( &( "p" ) )) # Ptr  |-> retval_2)
  **  (store_term target targ )
  **  ((( &( "target" ) )) # Ptr  |-> target)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "tail_ptr" ) )) # Ptr  |-> tail_ptr)
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_list_gen_safety_wit_3 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (thm: Z) (retval: Z) (retval_2: Z) (tail_ptr_p_v: Z) (check_list: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (term_alpha_eqn (t) (targ)))) (PreH4 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  ((( &( "tail_ptr" ) )) # Ptr  |-> tail_ptr_p_v)
  **  ((( &( "check_list" ) )) # Ptr  |-> check_list)
  **  (store_imply_res retval_2 (sep_impl (t)) )
  **  ((( &( "p" ) )) # Ptr  |-> retval_2)
  **  (store_term target targ )
  **  ((( &( "target" ) )) # Ptr  |-> target)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_list_gen_safety_wit_4 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (thm: Z) (tail_ptr: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (c: Z) (r: term) (tr: term) (pa: Z) (pc: Z)  (PreH1 : (t = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (term_alpha_eqn (t) (targ)))) (PreH6 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  ((( &( "p" ) )) # Ptr  |-> retval_2)
  **  ((&((retval_2)  # "imply_prop" ->ₛ "assum")) # Ptr  |-> pa)
  **  ((&((retval_2)  # "imply_prop" ->ₛ "concl")) # Ptr  |-> pc)
  **  (store_term pa r )
  **  (store_term pc tr )
  **  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> pa)
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
  **  ((( &( "new_node" ) )) # Ptr  |-> retval_3)
  **  (store_term target targ )
  **  ((( &( "target" ) )) # Ptr  |-> target)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "tail_ptr" ) )) # Ptr  |-> tail_ptr)
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition check_list_gen_entail_wit_1 :=
(
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (thm: Z) (target: Z)  (PreH1 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_rel (theo) (targ)) X )),
  (store_term thm theo )
  **  (store_term target targ )
|--
  EX (t: term)  (l: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) ( &( "check_list" ) ) l )
) \/
(
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (thm: Z) (target: Z)  (PreH1 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_rel (theo) (targ)) X )),
  (store_term thm theo )
  **  (store_term target targ )
|--
  EX (t: term)  (l: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) ( &( "check_list" ) ) l )
).

Definition check_list_gen_entail_wit_2 :=
(
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (tail_ptr: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (c: Z) (r: term) (tr: term) (pa: Z) (pc: Z)  (PreH1 : (t = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (term_alpha_eqn (t) (targ)))) (PreH6 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_term pa r )
  **  (store_term pc tr )
  **  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> pa)
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> retval_3)
|--
  EX (t_2: term)  (l_2: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t_2) (targ) (l_2)) X ) ”
  &&  (store_term pc t_2 )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) &((retval_3)  # "term_list" ->ₛ "next") l_2 )
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
) \/
(
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (tail_ptr: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (c: Z) (r: term) (tr: term) (pa: Z) (pc: Z)  (PreH1 : (t = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (term_alpha_eqn (t) (targ)))) (PreH6 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_term pa r )
  **  (store_term pc tr )
  **  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> pa)
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> retval_3)
|--
  EX (t_2: term)  (l_2: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t_2) (targ) (l_2)) X ) ”
  &&  (store_term pc t_2 )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) &((retval_3)  # "term_list" ->ₛ "next") l_2 )
).

Definition check_list_gen_return_wit_1 :=
(
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (retval: Z) (check_list: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (term_alpha_eqn (t) (targ)))) (PreH3 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (sll_term_list check_list l )
  **  (store_term target targ )
|--
  EX (t_2: term)  (l_2: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (term * (@list term))) ((makepair (t_2) (l_2)))) X ) ”
  &&  (store_term target targ )
  **  (sll_term_list check_list l_2 )
) \/
(
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (t: term) (l: (@list term)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (term_alpha_eqn (t) (targ)))) (PreH3 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  TT && emp 
|--
  EX (t_2: term) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (term * (@list term))) ((makepair (t_2) (l)))) X ) ”
  &&  emp
).

Definition check_list_gen_return_wit_2 :=
(
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (term_alpha_eqn (t) (targ)))) (PreH4 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
|--
  EX (t_2: term)  (l_2: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (term * (@list term))) ((makepair (t_2) (l_2)))) X ) ”
  &&  (store_term target targ )
  **  (sll_term_list 0 l_2 )
) \/
(
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (term_alpha_eqn (t) (targ)))) (PreH4 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
|--
  EX (t_2: term)  (l_2: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (term * (@list term))) ((makepair (t_2) (l_2)))) X ) ”
  &&  (store_term target targ )
  **  (sll_term_list 0 l_2 )
).

Definition check_list_gen_partial_solve_wit_1 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (thm: Z) (tail_ptr: Z)  (PreH1 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
.

Definition check_list_gen_partial_solve_wit_2 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (thm: Z) (tail_ptr: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (term_alpha_eqn (t) (targ)))) (PreH3 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (retval = 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
.

Definition check_list_gen_partial_solve_wit_3 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (thm: Z) (tail_ptr: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = (term_alpha_eqn (t) (targ)))) (PreH3 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (retval = 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_term thm t )
  **  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
.

Definition check_list_gen_partial_solve_wit_4 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (tail_ptr: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (term_alpha_eqn (t) (targ)))) (PreH4 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (retval_2 = 0) ”
  &&  “ (retval = 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
  **  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
.

Definition check_list_gen_partial_solve_wit_5 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (retval: Z) (retval_2: Z) (check_list: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (term_alpha_eqn (t) (targ)))) (PreH4 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (sll_term_list check_list l )
  **  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
|--
  “ (retval_2 = 0) ”
  &&  “ (retval = 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (sll_term_list check_list l )
  **  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
.

Definition check_list_gen_partial_solve_wit_6 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (tail_ptr: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = 0)) (PreH3 : (retval = (term_alpha_eqn (t) (targ)))) (PreH4 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval = 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
.

Definition check_list_gen_partial_solve_wit_7 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (tail_ptr: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = 0)) (PreH4 : (retval = (term_alpha_eqn (t) (targ)))) (PreH5 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> 0)
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (store_imply_res retval_2 (sep_impl (t)) )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (retval_2 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval = 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_imply_res retval_2 (sep_impl (t)) )
  **  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> 0)
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
.

Definition check_list_gen_partial_solve_wit_8 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (tail_ptr: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (c: Z) (r: term) (tr: term) (pa: Z) (pc: Z)  (PreH1 : (t = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (term_alpha_eqn (t) (targ)))) (PreH6 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  ((&((retval_2)  # "imply_prop" ->ₛ "assum")) # Ptr  |-> pa)
  **  ((&((retval_2)  # "imply_prop" ->ₛ "concl")) # Ptr  |-> pc)
  **  (store_term pa r )
  **  (store_term pc tr )
  **  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> pa)
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> retval_3)
|--
  “ (retval_2 <> 0) ”
  &&  “ (t = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr))) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval = 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  ((&((retval_2)  # "imply_prop" ->ₛ "assum")) # Ptr  |-> pa)
  **  ((&((retval_2)  # "imply_prop" ->ₛ "concl")) # Ptr  |-> pc)
  **  (store_term pa r )
  **  (store_term pc tr )
  **  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> pa)
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> retval_3)
.

Definition check_list_gen_partial_solve_wit_9 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (tail_ptr: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (c: Z) (r: term) (tr: term) (pa: Z) (pc: Z)  (PreH1 : (t = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval = 0)) (PreH5 : (retval = (term_alpha_eqn (t) (targ)))) (PreH6 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_ImplyProp retval_2 pa pc r tr )
  **  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> pa)
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> retval_3)
|--
  “ (t = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr))) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval = 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_ImplyProp retval_2 pa pc r tr )
  **  ((&((retval_3)  # "term_list" ->ₛ "element")) # Ptr  |-> pa)
  **  ((&((retval_3)  # "term_list" ->ₛ "next")) # Ptr  |-> 0)
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> retval_3)
.

Definition check_list_gen_partial_solve_wit_10 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (thm: Z) (tail_ptr: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (term_alpha_eqn (t) (targ)))) (PreH3 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (retval <> 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (store_term thm t )
  **  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
.

Definition check_list_gen_partial_solve_wit_11 :=
forall (theo: term) (targ: term) (X: ((term * (@list term)) -> (unit -> Prop))) (target: Z) (t: term) (l: (@list term)) (tail_ptr: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = (term_alpha_eqn (t) (targ)))) (PreH3 : ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X )),
  (store_term target targ )
  **  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  “ (retval <> 0) ”
  &&  “ (retval = (term_alpha_eqn (t) (targ))) ”
  &&  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_from_mid_rel (t) (targ) (l)) X ) ”
  &&  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
  **  (store_term target targ )
.

Definition check_list_gen_which_implies_wit_1 :=
(
forall (theo: term) (targ: term) (l: (@list term)) (tail_ptr: Z) ,
  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  EX (check_list: Z) ,
  ((( &( "check_list" ) )) # Ptr  |-> check_list)
  **  (sll_term_list check_list l )
) \/
(
forall (theo: term) (targ: term) (l: (@list term)) (tail_ptr: Z) ,
  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  EX (check_list: Z) ,
  ((( &( "check_list" ) )) # Ptr  |-> check_list)
  **  (sll_term_list check_list l )
).

Definition check_list_gen_which_implies_wit_2 :=
(
forall (theo: term) (targ: term) (ttm: term) (p: Z)  (PreH1 : (p <> 0)),
  (store_imply_res p (sep_impl (ttm)) )
|--
  EX (c: Z)  (r: term)  (tr: term)  (pa: Z)  (pc: Z) ,
  “ (ttm = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr))) ”
  &&  ((&((p)  # "imply_prop" ->ₛ "assum")) # Ptr  |-> pa)
  **  ((&((p)  # "imply_prop" ->ₛ "concl")) # Ptr  |-> pc)
  **  (store_term pa r )
  **  (store_term pc tr )
) \/
(
forall (theo: term) (targ: term) (ttm: term) (p: Z)  (PreH1 : (p <> 0)),
  (store_imply_res p (sep_impl (ttm)) )
|--
  EX (c: Z)  (r: term)  (tr: term)  (pa: Z)  (pc: Z) ,
  “ (ttm = (TermApply ((TermApply ((TermConst (CImpl) (c))) (r))) (tr))) ”
  &&  ((&((p)  # "imply_prop" ->ₛ "assum")) # Ptr  |-> pa)
  **  ((&((p)  # "imply_prop" ->ₛ "concl")) # Ptr  |-> pc)
  **  (store_term pa r )
  **  (store_term pc tr )
).

Definition check_list_gen_which_implies_wit_3 :=
(
forall (theo: term) (targ: term) (r: term) (tr: term) (pa: Z) (pc: Z) (p: Z)  (PreH1 : (p <> 0)),
  ((&((p)  # "imply_prop" ->ₛ "assum")) # Ptr  |-> pa)
  **  ((&((p)  # "imply_prop" ->ₛ "concl")) # Ptr  |-> pc)
  **  (store_term pa r )
  **  (store_term pc tr )
|--
  (store_ImplyProp p pa pc r tr )
) \/
(
forall (theo: term) (targ: term) (r: term) (tr: term) (pa: Z) (pc: Z) (p: Z)  (PreH1 : (p <> 0)),
  ((&((p)  # "imply_prop" ->ₛ "assum")) # Ptr  |-> pa)
  **  ((&((p)  # "imply_prop" ->ₛ "concl")) # Ptr  |-> pc)
  **  (store_term pa r )
  **  (store_term pc tr )
|--
  (store_ImplyProp p pa pc r tr )
).

Definition check_list_gen_which_implies_wit_3_split_goal_spatial :=
forall (theo: term) (targ: term) (r: term) (tr: term) (pa: Z) (pc: Z) (p: Z)  (PreH1 : (p <> 0)),
  ((&((p)  # "imply_prop" ->ₛ "assum")) # Ptr  |-> pa)
  **  ((&((p)  # "imply_prop" ->ₛ "concl")) # Ptr  |-> pc)
  **  (store_term pa r )
  **  (store_term pc tr )
|--
  (store_ImplyProp p pa pc r tr )
.

Definition check_list_gen_which_implies_wit_4 :=
(
forall (theo: term) (targ: term) (l: (@list term)) (tail_ptr: Z) ,
  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  EX (check_list: Z) ,
  ((( &( "check_list" ) )) # Ptr  |-> check_list)
  **  (sll_term_list check_list l )
) \/
(
forall (theo: term) (targ: term) (l: (@list term)) (tail_ptr: Z) ,
  (sllbseg_term_list ( &( "check_list" ) ) tail_ptr l )
  **  ((tail_ptr) # Ptr  |-> 0)
|--
  EX (check_list: Z) ,
  ((( &( "check_list" ) )) # Ptr  |-> check_list)
  **  (sll_term_list check_list l )
).

(*----- Function thm_apply -----*)

Definition thm_apply_safety_wit_1 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z)  (PreH1 : (res_type = 0)) (PreH2 : (v = 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (thm <> 0)) (PreH5 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  ((( &( "thm_ins" ) )) # Ptr  |-> retval)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((( &( "goal" ) )) # Ptr  |-> goal)
  **  (store_term goal g )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition thm_apply_safety_wit_2 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z)  (PreH1 : (retval = 0)) (PreH2 : (res_type = 0)) (PreH3 : (v = 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (thm <> 0)) (PreH6 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  ((( &( "thm_ins" ) )) # Ptr  |-> retval)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((( &( "goal" ) )) # Ptr  |-> goal)
  **  (store_term goal g )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition thm_apply_safety_wit_3 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z)  (PreH1 : (retval = 0)) (PreH2 : (res_type = 0)) (PreH3 : (v = 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (thm <> 0)) (PreH6 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 0)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  ((( &( "thm_ins" ) )) # Ptr  |-> retval)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((( &( "goal" ) )) # Ptr  |-> goal)
  **  (store_term goal g )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition thm_apply_safety_wit_4 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z)  (PreH1 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH2 : (thm_subst_allres_rel t l pq st )) (PreH3 : (retval <> 0)) (PreH4 : (res_type = 0)) (PreH5 : (v = 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (thm <> 0)) (PreH8 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )) (PreH9 : (retval_3 <> 0)),
  (store_term retval st )
  **  (store_term goal g )
  **  ((( &( "thm_ins" ) )) # Ptr  |-> retval)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  (store_partial_quant thm retval pq )
  **  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((( &( "goal" ) )) # Ptr  |-> goal)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition thm_apply_safety_wit_5 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z)  (PreH1 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH2 : (thm_subst_allres_rel t l pq st )) (PreH3 : (retval <> 0)) (PreH4 : (res_type = 0)) (PreH5 : (v = 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (thm <> 0)) (PreH8 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )) (PreH9 : (retval_3 <> 0)),
  (store_term retval st )
  **  (store_term goal g )
  **  ((( &( "thm_ins" ) )) # Ptr  |-> retval)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  (store_partial_quant thm retval pq )
  **  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 0)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((( &( "goal" ) )) # Ptr  |-> goal)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition thm_apply_safety_wit_6 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z)  (PreH1 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH2 : (thm_subst_allres_rel t l pq st )) (PreH3 : (retval <> 0)) (PreH4 : (res_type = 0)) (PreH5 : (v = 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (thm <> 0)) (PreH8 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )) (PreH9 : (retval_3 = 0)),
  (store_term retval st )
  **  (store_term goal g )
  **  ((( &( "thm_ins" ) )) # Ptr  |-> retval)
  **  ((( &( "thm" ) )) # Ptr  |-> thm)
  **  (store_partial_quant thm retval pq )
  **  ((( &( "res" ) )) # Ptr  |-> retval_2)
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  ((( &( "lis" ) )) # Ptr  |-> lis)
  **  ((( &( "goal" ) )) # Ptr  |-> goal)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition thm_apply_return_wit_1 :=
(
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z)  (PreH1 : (retval = 0)) (PreH2 : (res_type = 0)) (PreH3 : (v = 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (thm <> 0)) (PreH6 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 0)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> 0)
  **  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  (store_term goal g )
|--
  EX (sr: solve_res)  (t_2: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_2 )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval_2 sr )
) \/
(
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z)  (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (retval = 0)) (PreH4 : (res_type = 0)) (PreH5 : (v = 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (thm <> 0)) (PreH8 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 0)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> 0)
  **  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  (store_term goal g )
|--
  EX (sr: solve_res)  (t_2: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_2 )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval_2 sr )
).

Definition thm_apply_return_wit_2 :=
(
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z)  (PreH1 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH2 : (thm_subst_allres_rel t l pq st )) (PreH3 : (retval <> 0)) (PreH4 : (res_type = 0)) (PreH5 : (v = 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (thm <> 0)) (PreH8 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )) (PreH9 : (retval_3 <> 0)),
  (store_term retval st )
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 0)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
|--
  EX (sr: solve_res)  (t_2: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_2 )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval_2 sr )
) \/
(
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z)  (PreH1 : (1 <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (1 >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH6 : (thm_subst_allres_rel t l pq st )) (PreH7 : (retval <> 0)) (PreH8 : (res_type = 0)) (PreH9 : (v = 0)) (PreH10 : (retval_2 <> 0)) (PreH11 : (thm <> 0)) (PreH12 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )) (PreH13 : (retval_3 <> 0)),
  (store_term retval st )
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 0)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
|--
  EX (sr: solve_res)  (t_2: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_2 )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval_2 sr )
).

Definition thm_apply_return_wit_3 :=
(
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z) (v_2: Z) (retval_4: Z) (retval_5: Z) (t_2: term) (l_2: (@list term))  (PreH1 : ((@safeExec unit solve_res) (@ATrue unit) ((@applyf (term * (@list term)) (@ StateRelMonad.M  unit solve_res)) (get_list) ((makepair (t_2) (l_2)))) X )) (PreH2 : (retval_4 <> 0)) (PreH3 : (v_2 = 0)) (PreH4 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH5 : (thm_subst_allres_rel t l pq st )) (PreH6 : (retval <> 0)) (PreH7 : (res_type = 0)) (PreH8 : (v = 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (thm <> 0)) (PreH11 : (retval_3 = 0)),
  (store_term goal g )
  **  (sll_term_list retval_5 l_2 )
  **  (store_term retval st )
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> retval_5)
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
|--
  EX (sr: solve_res)  (t_3: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_3 )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval_2 sr )
) \/
(
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z) (v_2: Z) (retval_4: Z) (retval_5: Z) (t_2: term) (l_2: (@list term))  (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : ((@safeExec unit solve_res) (@ATrue unit) ((@applyf (term * (@list term)) (@ StateRelMonad.M  unit solve_res)) (get_list) ((makepair (t_2) (l_2)))) X )) (PreH4 : (retval_4 <> 0)) (PreH5 : (v_2 = 0)) (PreH6 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH7 : (thm_subst_allres_rel t l pq st )) (PreH8 : (retval <> 0)) (PreH9 : (res_type = 0)) (PreH10 : (v = 0)) (PreH11 : (retval_2 <> 0)) (PreH12 : (thm <> 0)) (PreH13 : (retval_3 = 0)),
  (store_term goal g )
  **  (sll_term_list retval_5 l_2 )
  **  (store_term retval st )
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> retval_5)
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
|--
  EX (sr: solve_res)  (t_3: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_3 )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval_2 sr )
).

Definition thm_apply_partial_solve_wit_1 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z)  (PreH1 : (thm <> 0)) (PreH2 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  (store_term thm t )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
|--
  “ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  (store_term thm t )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
.

Definition thm_apply_partial_solve_wit_2 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (retval: Z)  (PreH1 : (thm <> 0)) (PreH2 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  (store_term goal g )
|--
  “ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  (store_term goal g )
.

Definition thm_apply_partial_solve_wit_3 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (thm <> 0)) (PreH3 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  (store_solve_res retval_2 (SRBool (0)) )
  **  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  (store_term goal g )
|--
  “ (retval_2 <> 0) ”
  &&  “ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  (store_solve_res retval_2 (SRBool (0)) )
  **  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  (store_term goal g )
.

Definition thm_apply_partial_solve_wit_4 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z)  (PreH1 : (retval <> 0)) (PreH2 : (res_type = 0)) (PreH3 : (v = 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (thm <> 0)) (PreH6 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  (store_sub_thm_res thm retval t l )
  **  (store_term goal g )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (res_type = 0) ”
  &&  “ (v = 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  (store_sub_thm_res thm retval t l )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
.

Definition thm_apply_partial_solve_wit_5 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z)  (PreH1 : (thm_subst_allres_rel t l pq st )) (PreH2 : (retval <> 0)) (PreH3 : (res_type = 0)) (PreH4 : (v = 0)) (PreH5 : (retval_2 <> 0)) (PreH6 : (thm <> 0)) (PreH7 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  (store_partial_quant thm retval pq )
  **  (store_term retval st )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
|--
  “ (thm_subst_allres_rel t l pq st ) ”
  &&  “ (retval <> 0) ”
  &&  “ (res_type = 0) ”
  &&  “ (v = 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  (store_term retval st )
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
.

Definition thm_apply_partial_solve_wit_6 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z)  (PreH1 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH2 : (thm_subst_allres_rel t l pq st )) (PreH3 : (retval <> 0)) (PreH4 : (res_type = 0)) (PreH5 : (v = 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (thm <> 0)) (PreH8 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )) (PreH9 : (retval_3 = 0)),
  (store_term retval st )
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
  **  (sll_var_sub_list lis l )
|--
  “ (0 = 0) ”
  &&  “ (retval_3 = (term_alpha_eqn (st) (g))) ”
  &&  “ (thm_subst_allres_rel t l pq st ) ”
  &&  “ (retval <> 0) ”
  &&  “ (res_type = 0) ”
  &&  “ (v = 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  “ (retval_3 = 0) ”
  &&  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> 0)
  **  (store_term retval st )
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
.

Definition thm_apply_partial_solve_wit_7 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z) (v_2: Z)  (PreH1 : (v_2 = 0)) (PreH2 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH3 : (thm_subst_allres_rel t l pq st )) (PreH4 : (retval <> 0)) (PreH5 : (res_type = 0)) (PreH6 : (v = 0)) (PreH7 : (retval_2 <> 0)) (PreH8 : (thm <> 0)) (PreH9 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )) (PreH10 : (retval_3 = 0)),
  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> v_2)
  **  (store_term retval st )
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
|--
  “ (v_2 = 0) ”
  &&  “ (retval_3 = (term_alpha_eqn (st) (g))) ”
  &&  “ (thm_subst_allres_rel t l pq st ) ”
  &&  “ (retval <> 0) ”
  &&  “ (res_type = 0) ”
  &&  “ (v = 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  “ (retval_3 = 0) ”
  &&  (store_term retval st )
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> v_2)
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
.

Definition thm_apply_partial_solve_wit_8 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z) (v_2: Z) (retval_4: Z)  (PreH1 : (retval_4 <> 0)) (PreH2 : (v_2 = 0)) (PreH3 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH4 : (thm_subst_allres_rel t l pq st )) (PreH5 : (retval <> 0)) (PreH6 : (res_type = 0)) (PreH7 : (v = 0)) (PreH8 : (retval_2 <> 0)) (PreH9 : (thm <> 0)) (PreH10 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )) (PreH11 : (retval_3 = 0)),
  (store_term retval st )
  **  (store_term retval_4 st )
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> v_2)
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
|--
  “ ((term_alpha_eqn (st) (g)) = 0) ”
  &&  “ (thm_subst_allres_rel t l pq st ) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (v_2 = 0) ”
  &&  “ (retval_3 = (term_alpha_eqn (st) (g))) ”
  &&  “ (thm_subst_allres_rel t l pq st ) ”
  &&  “ (retval <> 0) ”
  &&  “ (res_type = 0) ”
  &&  “ (v = 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  “ (retval_3 = 0) ”
  &&  (store_term retval st )
  **  (store_term retval_4 st )
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> v_2)
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
.

Definition thm_apply_partial_solve_wit_9 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (thm: Z) (lis: Z) (goal: Z) (pq: partial_quant) (st: term) (retval: Z) (retval_2: Z) (res_type: Z) (v: Z) (retval_3: Z) (v_2: Z) (retval_4: Z)  (PreH1 : ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) solve_res) ((check_rel (st) (g))) (get_list)) X )) (PreH2 : (retval_4 <> 0)) (PreH3 : (v_2 = 0)) (PreH4 : (retval_3 = (term_alpha_eqn (st) (g)))) (PreH5 : (thm_subst_allres_rel t l pq st )) (PreH6 : (retval <> 0)) (PreH7 : (res_type = 0)) (PreH8 : (v = 0)) (PreH9 : (retval_2 <> 0)) (PreH10 : (thm <> 0)) (PreH11 : (retval_3 = 0)),
  (store_term retval st )
  **  (store_term retval_4 st )
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> v_2)
  **  (store_term goal g )
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
|--
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) solve_res) ((check_rel (st) (g))) (get_list)) X ) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) solve_res) ((check_rel (st) (g))) (get_list)) X ) ”
  &&  “ (retval_4 <> 0) ”
  &&  “ (v_2 = 0) ”
  &&  “ (retval_3 = (term_alpha_eqn (st) (g))) ”
  &&  “ (thm_subst_allres_rel t l pq st ) ”
  &&  “ (retval <> 0) ”
  &&  “ (res_type = 0) ”
  &&  “ (v = 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (thm <> 0) ”
  &&  “ (retval_3 = 0) ”
  &&  (store_term retval_4 st )
  **  (store_term goal g )
  **  (store_term retval st )
  **  ((&((retval_2)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> v_2)
  **  (store_partial_quant thm retval pq )
  **  ((&((retval_2)  # "solve_res" ->ₛ "type")) # Int  |-> 1)
  **  (sll_var_sub_list lis l )
.

Definition thm_apply_which_implies_wit_1 :=
(
forall (t: term) (g: term) (res: Z) ,
  (store_solve_res res (SRBool (0)) )
|--
  EX (res_type: Z)  (v: Z) ,
  “ (res_type = 0) ”
  &&  “ (v = 0) ”
  &&  ((&((res)  # "solve_res" ->ₛ "type")) # Int  |-> res_type)
  **  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
) \/
(
forall (t: term) (g: term) (res: Z) ,
  (store_solve_res res (SRBool (0)) )
|--
  ((&((res)  # "solve_res" ->ₛ "type")) # Int  |-> 0)
  **  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> 0)
).

Definition thm_apply_which_implies_wit_1_split_goal_spatial :=
forall (t: term) (g: term) (res: Z) ,
  (store_solve_res res (SRBool (0)) )
|--
  ((&((res)  # "solve_res" ->ₛ "type")) # Int  |-> 0)
  **  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> 0)
.

Definition thm_apply_which_implies_wit_2 :=
(
forall (t: term) (l: (@list var_sub)) (g: term) (thm_ins: Z) (thm: Z)  (PreH1 : (thm_ins <> 0)),
  (store_sub_thm_res thm thm_ins t l )
|--
  EX (pq: partial_quant)  (st: term) ,
  “ (thm_subst_allres_rel t l pq st ) ”
  &&  (store_partial_quant thm thm_ins pq )
  **  (store_term thm_ins st )
) \/
(
forall (t: term) (l: (@list var_sub)) (g: term) (thm_ins: Z) (thm: Z)  (PreH1 : (thm_ins <> 0)),
  (store_sub_thm_res thm thm_ins t l )
|--
  EX (pq: partial_quant)  (st: term) ,
  “ (thm_subst_allres_rel t l pq st ) ”
  &&  (store_partial_quant thm thm_ins pq )
  **  (store_term thm_ins st )
).

Definition thm_apply_which_implies_wit_3 :=
(
forall (t: term) (g: term) (pq: partial_quant) (st: term) (res: Z) (v: Z)  (PreH1 : (v = 0)),
  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
|--
  EX (v_2: Z) ,
  “ (v_2 = 0) ”
  &&  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> v_2)
) \/
(
forall (t: term) (g: term) (pq: partial_quant) (st: term) (res: Z) (v: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (v = 0)),
  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
|--
  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> 0)
).

Definition thm_apply_which_implies_wit_3_split_goal_spatial :=
forall (t: term) (g: term) (pq: partial_quant) (st: term) (res: Z) (v: Z)  (PreH1 : (v <= INT_MAX)) (PreH2 : (v >= INT_MIN)) (PreH3 : (v = 0)),
  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "ans")) # Int  |-> v)
|--
  ((&((res)  # "solve_res" ->ₛ "d" .ₛ "list")) # Ptr  |-> 0)
.

Definition thm_apply_which_implies_wit_4 :=
(
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (pq: partial_quant) (st: term)  (PreH1 : ((term_alpha_eqn (st) (g)) = 0)) (PreH2 : (thm_subst_allres_rel t l pq st )) (PreH3 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  TT && emp 
|--
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) solve_res) ((check_rel (st) (g))) (get_list)) X ) ”
  &&  emp
) \/
(
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (pq: partial_quant) (st: term)  (PreH1 : ((term_alpha_eqn (st) (g)) = 0)) (PreH2 : (thm_subst_allres_rel t l pq st )) (PreH3 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  TT && emp 
|--
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) solve_res) ((check_rel (st) (g))) (get_list)) X ) ”
  &&  emp
).

Definition thm_apply_which_implies_wit_4_split_goal_1 :=
forall (t: term) (l: (@list var_sub)) (g: term) (X: (solve_res -> (unit -> Prop))) (pq: partial_quant) (st: term)  (PreH1 : ((term_alpha_eqn (st) (g)) = 0)) (PreH2 : (thm_subst_allres_rel t l pq st )) (PreH3 : ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X )),
  ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) solve_res) ((check_rel (st) (g))) (get_list)) X )
.

(* Shallow FunAssertion specs for thm_apply. *)
Definition thm_apply_sig : FuncSig := ([ * struct "term";  * struct "var_sub_list";  * struct "term"],  * struct "solve_res")%ctype.

Definition thm_apply_high_level_spec : naive_C_Rules.Spec thm_apply_sig :=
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

Definition thm_apply_implementation : naive_C_Rules.Spec thm_apply_sig :=
  fun F =>
ALL (t: term),
ALL (l: (@list var_sub)),
ALL (g: term),
ALL (X: (solve_res -> (unit -> Prop))),
HoareFun ([ * struct "term";  * struct "var_sub_list";  * struct "term"],  * struct "solve_res")%ctype
  (fun '((_ as thm), ((_ as lis), (_ as goal))) =>
  (“ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t) (l) (g)) X ) ”
  &&  (store_term thm t )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )))
  (fun '((_ as thm), ((_ as lis), (_ as goal))) retval =>
  (EX (sr: solve_res)  (t_2: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_2 )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval sr )))
  F.

Definition thm_apply_implementation_entail_high_level_spec :=
forall (t: term) (l: (@list var_sub)) (g: term) (thm: Z) (lis: Z) (goal: Z) ,
  ((store_term thm t )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g ))
|--
EX (t_2: term) (l_2: (@list var_sub)) (g_2: term) (X: (solve_res -> (unit -> Prop))) ,
  (“ (thm <> 0) ”
  &&  “ ((@safeExec unit solve_res) (@ATrue unit) (thm_app_rel (t_2) (l_2) (g_2)) X ) ”
  &&  (store_term thm t_2 )
  **  (sll_var_sub_list lis l_2 )
  **  (store_term goal g_2 ))
  **
  (ALL (retval: Z),
  (EX (sr: solve_res)  (t_3: term) ,
  “ ((@safeExec unit solve_res) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ solve_res) (sr)) X ) ”
  &&  (store_term thm t_3 )
  **  (sll_var_sub_list lis l_2 )
  **  (store_term goal g_2 )
  **  (store_solve_res retval sr ))
  -*
  (EX (t_after: term) ,
  (store_term thm t_after )
  **  (sll_var_sub_list lis l )
  **  (store_term goal g )
  **  (store_solve_res retval (thm_app_result (t) (l) (g)) )))
.

(* Shallow FunAssertion specs for check_list_gen. *)
Definition check_list_gen_sig : FuncSig := ([ * struct "term";  * struct "term"],  * struct "term_list")%ctype.

Definition check_list_gen_low_level_spec_aux : naive_C_Rules.Spec check_list_gen_sig :=
  fun F =>
ALL B : Type,
ALL (theo: term),
ALL (targ: term),
ALL (c: ((term * (@list term)) -> (@ StateRelMonad.M  unit B))),
ALL (X: (B -> (unit -> Prop))),
HoareFun ([ * struct "term";  * struct "term"],  * struct "term_list")%ctype
  (fun '((_ as thm), (_ as target)) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) B) ((check_rel (theo) (targ))) (c)) X ) ”
  &&  (store_term thm theo )
  **  (store_term target targ )))
  (fun '((_ as thm), (_ as target)) retval =>
  (EX (t: term)  (l: (@list term)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (term * (@list term)) (@ StateRelMonad.M  unit B)) (c) ((makepair (t) (l)))) X ) ”
  &&  (store_term target targ )
  **  (sll_term_list retval l )))
  F.

Definition check_list_gen_low_level_spec : naive_C_Rules.Spec check_list_gen_sig :=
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

Definition check_list_gen_default : naive_C_Rules.Spec check_list_gen_sig :=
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

Definition check_list_gen_low_level_spec_entail_low_level_spec_aux :=
forall (B: Type) (theo: term) (targ: term) (c: ((term * (@list term)) -> (@ StateRelMonad.M  unit B))) (X: (B -> (unit -> Prop))) (thm: Z) (target: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( StateRelMonad.M  unit) _ (term * (@list term)) B) ((check_rel (theo) (targ))) (c)) X ) ”
  &&  (store_term thm theo )
  **  (store_term target targ ))
|--
EX (theo_2: term) (targ_2: term) (X_2: ((term * (@list term)) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (term * (@list term))) (@ATrue unit) (check_rel (theo_2) (targ_2)) X_2 ) ”
  &&  (store_term thm theo_2 )
  **  (store_term target targ_2 ))
  **
  (ALL (retval: Z),
  (EX (t_2: term)  (l_2: (@list term)) ,
  “ ((@safeExec unit (term * (@list term))) (@ATrue unit) ((@Monad.ret ( StateRelMonad.M  unit) _ (term * (@list term))) ((makepair (t_2) (l_2)))) X_2 ) ”
  &&  (store_term target targ_2 )
  **  (sll_term_list retval l_2 ))
  -*
  (EX (t: term)  (l: (@list term)) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (term * (@list term)) (@ StateRelMonad.M  unit B)) (c) ((makepair (t) (l)))) X ) ”
  &&  (store_term target targ )
  **  (sll_term_list retval l )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.

Axiom proof_of_sub_thm_safety_wit_1 : sub_thm_safety_wit_1.
Axiom proof_of_sub_thm_safety_wit_2 : sub_thm_safety_wit_2.
Axiom proof_of_sub_thm_safety_wit_3 : sub_thm_safety_wit_3.
Axiom proof_of_sub_thm_return_wit_1 : sub_thm_return_wit_1.
Axiom proof_of_sub_thm_return_wit_2 : sub_thm_return_wit_2.
Axiom proof_of_sub_thm_return_wit_3 : sub_thm_return_wit_3.
Axiom proof_of_sub_thm_partial_solve_wit_1 : sub_thm_partial_solve_wit_1.
Axiom proof_of_sub_thm_partial_solve_wit_2 : sub_thm_partial_solve_wit_2.
Axiom proof_of_sub_thm_partial_solve_wit_3_pure : sub_thm_partial_solve_wit_3_pure.
Axiom proof_of_sub_thm_partial_solve_wit_3 : sub_thm_partial_solve_wit_3.
Axiom proof_of_sub_thm_partial_solve_wit_4 : sub_thm_partial_solve_wit_4.
Axiom proof_of_sub_thm_which_implies_wit_1 : sub_thm_which_implies_wit_1.
Axiom proof_of_sub_thm_which_implies_wit_2 : sub_thm_which_implies_wit_2.
Axiom proof_of_separate_imply_safety_wit_1 : separate_imply_safety_wit_1.
Axiom proof_of_separate_imply_safety_wit_2 : separate_imply_safety_wit_2.
Axiom proof_of_separate_imply_safety_wit_3 : separate_imply_safety_wit_3.
Axiom proof_of_separate_imply_safety_wit_4 : separate_imply_safety_wit_4.
Axiom proof_of_separate_imply_safety_wit_5 : separate_imply_safety_wit_5.
Axiom proof_of_separate_imply_safety_wit_6 : separate_imply_safety_wit_6.
Axiom proof_of_separate_imply_safety_wit_7 : separate_imply_safety_wit_7.
Axiom proof_of_separate_imply_safety_wit_8 : separate_imply_safety_wit_8.
Axiom proof_of_separate_imply_return_wit_1 : separate_imply_return_wit_1.
Axiom proof_of_separate_imply_return_wit_2 : separate_imply_return_wit_2.
Axiom proof_of_separate_imply_return_wit_3 : separate_imply_return_wit_3.
Axiom proof_of_separate_imply_return_wit_4 : separate_imply_return_wit_4.
Axiom proof_of_separate_imply_return_wit_5 : separate_imply_return_wit_5.
Axiom proof_of_separate_imply_partial_solve_wit_1 : separate_imply_partial_solve_wit_1.
Axiom proof_of_separate_imply_partial_solve_wit_2 : separate_imply_partial_solve_wit_2.
Axiom proof_of_separate_imply_partial_solve_wit_3 : separate_imply_partial_solve_wit_3.
Axiom proof_of_separate_imply_partial_solve_wit_4 : separate_imply_partial_solve_wit_4.
Axiom proof_of_separate_imply_partial_solve_wit_5 : separate_imply_partial_solve_wit_5.
Axiom proof_of_separate_imply_partial_solve_wit_6 : separate_imply_partial_solve_wit_6.
Axiom proof_of_separate_imply_partial_solve_wit_7 : separate_imply_partial_solve_wit_7.
Axiom proof_of_separate_imply_which_implies_wit_1 : separate_imply_which_implies_wit_1.
Axiom proof_of_separate_imply_which_implies_wit_2 : separate_imply_which_implies_wit_2.
Axiom proof_of_separate_imply_which_implies_wit_3 : separate_imply_which_implies_wit_3.
Axiom proof_of_separate_imply_which_implies_wit_4 : separate_imply_which_implies_wit_4.
Axiom proof_of_separate_imply_which_implies_wit_5 : separate_imply_which_implies_wit_5.
Axiom proof_of_separate_imply_which_implies_wit_6 : separate_imply_which_implies_wit_6.
Axiom proof_of_check_list_gen_safety_wit_1 : check_list_gen_safety_wit_1.
Axiom proof_of_check_list_gen_safety_wit_2 : check_list_gen_safety_wit_2.
Axiom proof_of_check_list_gen_safety_wit_3 : check_list_gen_safety_wit_3.
Axiom proof_of_check_list_gen_safety_wit_4 : check_list_gen_safety_wit_4.
Axiom proof_of_check_list_gen_entail_wit_1 : check_list_gen_entail_wit_1.
Axiom proof_of_check_list_gen_entail_wit_2 : check_list_gen_entail_wit_2.
Axiom proof_of_check_list_gen_return_wit_1 : check_list_gen_return_wit_1.
Axiom proof_of_check_list_gen_return_wit_2 : check_list_gen_return_wit_2.
Axiom proof_of_check_list_gen_partial_solve_wit_1 : check_list_gen_partial_solve_wit_1.
Axiom proof_of_check_list_gen_partial_solve_wit_2 : check_list_gen_partial_solve_wit_2.
Axiom proof_of_check_list_gen_partial_solve_wit_3 : check_list_gen_partial_solve_wit_3.
Axiom proof_of_check_list_gen_partial_solve_wit_4 : check_list_gen_partial_solve_wit_4.
Axiom proof_of_check_list_gen_partial_solve_wit_5 : check_list_gen_partial_solve_wit_5.
Axiom proof_of_check_list_gen_partial_solve_wit_6 : check_list_gen_partial_solve_wit_6.
Axiom proof_of_check_list_gen_partial_solve_wit_7 : check_list_gen_partial_solve_wit_7.
Axiom proof_of_check_list_gen_partial_solve_wit_8 : check_list_gen_partial_solve_wit_8.
Axiom proof_of_check_list_gen_partial_solve_wit_9 : check_list_gen_partial_solve_wit_9.
Axiom proof_of_check_list_gen_partial_solve_wit_10 : check_list_gen_partial_solve_wit_10.
Axiom proof_of_check_list_gen_partial_solve_wit_11 : check_list_gen_partial_solve_wit_11.
Axiom proof_of_check_list_gen_which_implies_wit_1 : check_list_gen_which_implies_wit_1.
Axiom proof_of_check_list_gen_which_implies_wit_2 : check_list_gen_which_implies_wit_2.
Axiom proof_of_check_list_gen_which_implies_wit_3 : check_list_gen_which_implies_wit_3.
Axiom proof_of_check_list_gen_which_implies_wit_4 : check_list_gen_which_implies_wit_4.
Axiom proof_of_thm_apply_safety_wit_1 : thm_apply_safety_wit_1.
Axiom proof_of_thm_apply_safety_wit_2 : thm_apply_safety_wit_2.
Axiom proof_of_thm_apply_safety_wit_3 : thm_apply_safety_wit_3.
Axiom proof_of_thm_apply_safety_wit_4 : thm_apply_safety_wit_4.
Axiom proof_of_thm_apply_safety_wit_5 : thm_apply_safety_wit_5.
Axiom proof_of_thm_apply_safety_wit_6 : thm_apply_safety_wit_6.
Axiom proof_of_thm_apply_return_wit_1 : thm_apply_return_wit_1.
Axiom proof_of_thm_apply_return_wit_2 : thm_apply_return_wit_2.
Axiom proof_of_thm_apply_return_wit_3 : thm_apply_return_wit_3.
Axiom proof_of_thm_apply_partial_solve_wit_1 : thm_apply_partial_solve_wit_1.
Axiom proof_of_thm_apply_partial_solve_wit_2 : thm_apply_partial_solve_wit_2.
Axiom proof_of_thm_apply_partial_solve_wit_3 : thm_apply_partial_solve_wit_3.
Axiom proof_of_thm_apply_partial_solve_wit_4 : thm_apply_partial_solve_wit_4.
Axiom proof_of_thm_apply_partial_solve_wit_5 : thm_apply_partial_solve_wit_5.
Axiom proof_of_thm_apply_partial_solve_wit_6 : thm_apply_partial_solve_wit_6.
Axiom proof_of_thm_apply_partial_solve_wit_7 : thm_apply_partial_solve_wit_7.
Axiom proof_of_thm_apply_partial_solve_wit_8 : thm_apply_partial_solve_wit_8.
Axiom proof_of_thm_apply_partial_solve_wit_9 : thm_apply_partial_solve_wit_9.
Axiom proof_of_thm_apply_which_implies_wit_1 : thm_apply_which_implies_wit_1.
Axiom proof_of_thm_apply_which_implies_wit_2 : thm_apply_which_implies_wit_2.
Axiom proof_of_thm_apply_which_implies_wit_3 : thm_apply_which_implies_wit_3.
Axiom proof_of_thm_apply_which_implies_wit_4 : thm_apply_which_implies_wit_4.
Axiom proof_of_thm_apply_implementation_entail_high_level_spec : thm_apply_implementation_entail_high_level_spec.
Axiom proof_of_check_list_gen_low_level_spec_entail_low_level_spec_aux : check_list_gen_low_level_spec_entail_low_level_spec_aux.

End VC_Correct.
