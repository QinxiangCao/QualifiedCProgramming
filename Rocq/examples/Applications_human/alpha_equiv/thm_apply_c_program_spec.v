From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.alpha_equiv Require Export thm_apply_c_program.
Require Import SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import ast_lib.
Require Import thm_apply_lib.
Require Import malloc.
Require Import super_poly_sll2.
Module Export ProgramPredicates := thm_apply_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module thm_apply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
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
End WithCEnv.
End thm_apply.
Module check_list_gen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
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
Definition default : naive_C_Rules.Spec ([ * struct "term";  * struct "term"],  * struct "term_list")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.check_list_gen.default.
End WithCEnv.
End check_list_gen.
Module separate_imply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term"],  * struct "imply_prop")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.separate_imply.default.
End WithCEnv.
End separate_imply.
Module sub_thm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * struct "var_sub_list"],  * struct "term")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.sub_thm.default.
End WithCEnv.
End sub_thm.
Module alpha_equiv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * struct "term"], i32)%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.alpha_equiv.default.
End WithCEnv.
End alpha_equiv.
Module subst_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * i8;  * struct "term"],  * struct "term")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.subst_term.default.
End WithCEnv.
End subst_term.
Module subst_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8;  * struct "term"],  * struct "term")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.subst_var.default.
End WithCEnv.
End subst_var.
Module strcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], i32)%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.strcmp.default.
End WithCEnv.
End strcmp.
Module strdup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8],  * i8)%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.strdup.default.
End WithCEnv.
End strdup.
Module free_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term_list"], void)%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.free_term_list.default.
End WithCEnv.
End free_term_list.
Module free_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term"], void)%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.free_term.default.
End WithCEnv.
End free_term.
Module free_imply_prop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "imply_prop"], void)%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.free_imply_prop.default.
End WithCEnv.
End free_imply_prop.
Module free_str.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i8], void)%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.free_str.default.
End WithCEnv.
End free_str.
Module copy_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term_list"],  * struct "term_list")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.copy_term_list.default.
End WithCEnv.
End copy_term_list.
Module copy_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term"],  * struct "term")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.copy_term.default.
End WithCEnv.
End copy_term.
Module createImplyProp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "term";  * struct "term"],  * struct "imply_prop")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.createImplyProp.default.
End WithCEnv.
End createImplyProp.
Module malloc_solve_res.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "solve_res")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.malloc_solve_res.default.
End WithCEnv.
End malloc_solve_res.
Module malloc_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "term_list")%ctype := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.Specs.malloc_term_list.default.
End WithCEnv.
End malloc_term_list.
End Specs.

Module FnPtrSpec.
Module thm_apply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "thm_apply" ) ) Specs.thm_apply.high_level_spec.
Definition implementation : Assertion :=
  func_ptr_spec ( &( "thm_apply" ) ) Specs.thm_apply.implementation.
End WithCEnv.
End thm_apply.
Module check_list_gen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition low_level_spec_aux : Assertion :=
  func_ptr_spec ( &( "check_list_gen" ) ) Specs.check_list_gen.low_level_spec_aux.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "check_list_gen" ) ) Specs.check_list_gen.low_level_spec.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.check_list_gen.default.
End WithCEnv.
End check_list_gen.
Module separate_imply.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.separate_imply.default.
End WithCEnv.
End separate_imply.
Module sub_thm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.sub_thm.default.
End WithCEnv.
End sub_thm.
Module alpha_equiv.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.alpha_equiv.default.
End WithCEnv.
End alpha_equiv.
Module subst_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.subst_term.default.
End WithCEnv.
End subst_term.
Module subst_var.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.subst_var.default.
End WithCEnv.
End subst_var.
Module strcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.strcmp.default.
End WithCEnv.
End strcmp.
Module strdup.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.strdup.default.
End WithCEnv.
End strdup.
Module free_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.free_term_list.default.
End WithCEnv.
End free_term_list.
Module free_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.free_term.default.
End WithCEnv.
End free_term.
Module free_imply_prop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.free_imply_prop.default.
End WithCEnv.
End free_imply_prop.
Module free_str.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.free_str.default.
End WithCEnv.
End free_str.
Module copy_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.copy_term_list.default.
End WithCEnv.
End copy_term_list.
Module copy_term.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.copy_term.default.
End WithCEnv.
End copy_term.
Module createImplyProp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.createImplyProp.default.
End WithCEnv.
End createImplyProp.
Module malloc_solve_res.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.malloc_solve_res.default.
End WithCEnv.
End malloc_solve_res.
Module malloc_term_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Definition default : Assertion := SimpleC.EE.Applications_human.alpha_equiv.ast_h_program_spec.FnPtrSpec.malloc_term_list.default.
End WithCEnv.
End malloc_term_list.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutimply_prop : @RecordLayoutimply_prop CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsolve_res : @RecordLayoutsolve_res CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub_list : @RecordLayoutvar_sub_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutvar_sub : @RecordLayoutvar_sub CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm_list : @RecordLayoutterm_list CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S3 : @RecordLayoutAnonymous_ast_S3 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S2 : @RecordLayoutAnonymous_ast_S2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_S1 : @RecordLayoutAnonymous_ast_S1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutterm : @RecordLayoutterm CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U2 : @RecordLayoutAnonymous_ast_U2 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_ast_U1 : @RecordLayoutAnonymous_ast_U1 CEnv thm_apply_c_program.ProgramArch.pointer_model}.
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

End NamedFunctionSpecs.
