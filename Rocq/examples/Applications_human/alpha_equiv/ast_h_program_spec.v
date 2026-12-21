From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.alpha_equiv Require Export ast_h_program.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import ast_lib.
Require Import thm_apply_lib.
Require Import malloc.
Require Import super_poly_sll2.
Module Export ProgramPredicates := ast_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module thm_apply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End thm_apply.
Module check_list_gen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End check_list_gen.
Module separate_imply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End separate_imply.
Module sub_thm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End sub_thm.
Module alpha_equiv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End alpha_equiv.
Module subst_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End subst_term.
Module subst_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End subst_var.
Module strcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End strcmp.
Module strdup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End strdup.
Module free_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term_list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "term_list"], void)%ctype
  (fun list_2 =>
  (EX (l: (@list term)) ,
  (sll_term_list list_2 l )))
  (fun list_2 (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_term_list.
Module free_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "term"], void)%ctype
  (fun t =>
  (EX (_term: term) ,
  (store_term t _term )))
  (fun t (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_term.
Module free_imply_prop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End free_imply_prop.
Module free_str.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End free_str.
Module copy_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End copy_term_list.
Module copy_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End copy_term.
Module createImplyProp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End createImplyProp.
Module malloc_solve_res.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "solve_res")%ctype :=
  fun F =>
HoareFun ([],  * struct "solve_res")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  (store_solve_res retval (SRBool (0)) )))
  F.
End WithCEnv.
End malloc_solve_res.
Module malloc_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "term_list")%ctype :=
  fun F =>
HoareFun ([],  * struct "term_list")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "term_list"))) ->ₛ "element")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "term_list"))) ->ₛ "next")) # Ptr  |-> 0)))
  F.
End WithCEnv.
End malloc_term_list.
End Specs.

Module FnPtrSpec.
Module thm_apply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "thm_apply" ) ) Specs.thm_apply.high_level_spec.
End WithCEnv.
End thm_apply.
Module check_list_gen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "check_list_gen" ) ) Specs.check_list_gen.default.
End WithCEnv.
End check_list_gen.
Module separate_imply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "separate_imply" ) ) Specs.separate_imply.default.
End WithCEnv.
End separate_imply.
Module sub_thm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sub_thm" ) ) Specs.sub_thm.default.
End WithCEnv.
End sub_thm.
Module alpha_equiv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "alpha_equiv" ) ) Specs.alpha_equiv.default.
End WithCEnv.
End alpha_equiv.
Module subst_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "subst_term" ) ) Specs.subst_term.default.
End WithCEnv.
End subst_term.
Module subst_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "subst_var" ) ) Specs.subst_var.default.
End WithCEnv.
End subst_var.
Module strcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strcmp" ) ) Specs.strcmp.default.
End WithCEnv.
End strcmp.
Module strdup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strdup" ) ) Specs.strdup.default.
End WithCEnv.
End strdup.
Module free_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_term_list" ) ) Specs.free_term_list.default.
End WithCEnv.
End free_term_list.
Module free_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_term" ) ) Specs.free_term.default.
End WithCEnv.
End free_term.
Module free_imply_prop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_imply_prop" ) ) Specs.free_imply_prop.default.
End WithCEnv.
End free_imply_prop.
Module free_str.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_str" ) ) Specs.free_str.default.
End WithCEnv.
End free_str.
Module copy_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_term_list" ) ) Specs.copy_term_list.default.
End WithCEnv.
End copy_term_list.
Module copy_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_term" ) ) Specs.copy_term.default.
End WithCEnv.
End copy_term.
Module createImplyProp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "createImplyProp" ) ) Specs.createImplyProp.default.
End WithCEnv.
End createImplyProp.
Module malloc_solve_res.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_solve_res" ) ) Specs.malloc_solve_res.default.
End WithCEnv.
End malloc_solve_res.
Module malloc_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_term_list" ) ) Specs.malloc_term_list.default.
End WithCEnv.
End malloc_term_list.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv ast_h_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv ast_h_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
