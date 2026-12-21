From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.cnf_trans Require Export cnf_trans_c_program.
Import naive_C_Rules.
Require Import smt_lang_lib.
Require Import cnf_trans_lib.
Require Import malloc.
Require Import super_poly_sll2.
Module Export ProgramPredicates := cnf_trans_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module prop2cnf.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "SmtProp";  * struct "PreData"], i32)%ctype :=
  fun F =>
ALL (prop: smt_prop),
ALL (clist: (@list (@list Z))),
ALL (pcnt: Z),
ALL (ccnt: Z),
HoareFun ([ * struct "SmtProp";  * struct "PreData"], i32)%ctype
  (fun '((_ as p), (_ as data)) =>
  (“ ((prop_cnt_inf_SmtProp (prop)) <= pcnt) ”
  &&  “ ((SmtProp_size (prop)) <= 10000) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= (40000 - (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt <= (40000 - (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist pcnt ccnt )))
  (fun '((_ as p), (_ as data)) retval =>
  (EX (clist': (@list (@list Z)))  (pcnt': Z)  (ccnt': Z)  (res: Z) ,
  “ ((make_prop2cnf_ret ((make_predata (clist') (pcnt') (ccnt'))) (res)) = (prop2cnf_logic (prop) ((make_predata (clist) (pcnt) (ccnt))))) ”
  &&  “ (retval = res) ”
  &&  “ (res <> 0) ”
  &&  “ (res <= pcnt') ”
  &&  “ ((-res) <= pcnt') ”
  &&  “ (((@Zlength (@list Z)) (clist')) <= (((@Zlength (@list Z)) (clist)) + (4 * (SmtProp_size (prop)) ) )) ”
  &&  “ (pcnt' <= (pcnt + (SmtProp_size (prop)) )) ”
  &&  (store_SmtProp p prop )
  **  (store_predata data clist' pcnt' ccnt' )))
  F.
End WithCEnv.
End prop2cnf.
Module clause_gen_binary.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * struct "PreData"], void)%ctype :=
  fun F =>
ALL (clist: (@list (@list Z))),
ALL (pcnt: Z),
ALL (ccnt: Z),
ALL (bop: SmtPropBop),
ALL (max_size: Z),
HoareFun ([i32; i32; i32; i32;  * struct "PreData"], void)%ctype
  (fun '((_ as p1), ((_ as p2), ((_ as p3), ((_ as op), (_ as data))))) =>
  (“ (p1 <> 0) ”
  &&  “ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (p1 <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p1) <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (op = (SmtPBID (bop))) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (store_predata data clist pcnt ccnt )))
  (fun '((_ as p1), ((_ as p2), ((_ as p3), ((_ as op), (_ as data))))) (_ : unit) =>
  (“ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_binary (p1) (p2) (p3) (bop))) (clist)) pcnt (ccnt + (iff2cnf_length_binary (p1) (p2) (p3) (bop)) ) )))
  F.
End WithCEnv.
End clause_gen_binary.
Module clause_gen_unary.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * struct "PreData"], void)%ctype :=
  fun F =>
ALL (clist: (@list (@list Z))),
ALL (pcnt: Z),
ALL (ccnt: Z),
ALL (max_size: Z),
HoareFun ([i32; i32;  * struct "PreData"], void)%ctype
  (fun '((_ as p2), ((_ as p3), (_ as data))) =>
  (“ (p2 <> 0) ”
  &&  “ (p3 <> 0) ”
  &&  “ (((prop_cnt_inf (clist)) + 1 ) <= pcnt) ”
  &&  “ (p2 <= pcnt) ”
  &&  “ (p3 <= pcnt) ”
  &&  “ ((-p2) <= pcnt) ”
  &&  “ ((-p3) <= pcnt) ”
  &&  “ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  “ (pcnt <= 40000) ”
  &&  (store_predata data clist pcnt ccnt )))
  (fun '((_ as p2), ((_ as p3), (_ as data))) (_ : unit) =>
  (“ (((@Zlength (@list Z)) (clist)) <= max_size) ”
  &&  “ (max_size <= 40000) ”
  &&  (store_predata data ((@app (@list Z)) ((iff2cnf_unary (p2) (p3))) (clist)) pcnt (ccnt + 2 ) )))
  F.
End WithCEnv.
End clause_gen_unary.
Module free_cnf_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "cnf_list"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "cnf_list"], void)%ctype
  (fun list_2 =>
  (EX (s: Z)  (c: Z)  (n: Z) ,
  “ (list_2 <> 0) ”
  &&  ((&(((RE_const (list_2) (FET_struct "cnf_list"))) ->ₛ "size")) # Int  |-> s)
  **  ((&(((RE_const (list_2) (FET_struct "cnf_list"))) ->ₛ "clause")) # Ptr  |-> c)
  **  ((&(((RE_const (list_2) (FET_struct "cnf_list"))) ->ₛ "next")) # Ptr  |-> n)))
  (fun list_2 (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_cnf_list.
Module malloc_cnf_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "cnf_list")%ctype :=
  fun F =>
HoareFun ([],  * struct "cnf_list")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "cnf_list"))) ->ₛ "size")) # Int  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "cnf_list"))) ->ₛ "clause")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "cnf_list"))) ->ₛ "next")) # Ptr  |-> 0)))
  F.
End WithCEnv.
End malloc_cnf_list.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32], void)%ctype
  (fun array =>
  (EX (n: Z)  (l: (@list Z)) ,
  “ (array <> 0) ”
  &&  “ (n > 0) ”
  &&  (IntArray.full array n l )))
  (fun array (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun size =>
  (“ (size > 0) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval size (all_zero_list (size)) )))
  F.
End WithCEnv.
End malloc_int_array.
End Specs.

Module FnPtrSpec.
Module prop2cnf.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "prop2cnf" ) ) Specs.prop2cnf.default.
End WithCEnv.
End prop2cnf.
Module clause_gen_binary.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_gen_binary" ) ) Specs.clause_gen_binary.default.
End WithCEnv.
End clause_gen_binary.
Module clause_gen_unary.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clause_gen_unary" ) ) Specs.clause_gen_unary.default.
End WithCEnv.
End clause_gen_unary.
Module free_cnf_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_cnf_list" ) ) Specs.free_cnf_list.default.
End WithCEnv.
End free_cnf_list.
Module malloc_cnf_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_cnf_list" ) ) Specs.malloc_cnf_list.default.
End WithCEnv.
End malloc_cnf_list.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End WithCEnv.
End malloc_int_array.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutPreData : @RecordLayoutPreData CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutcnf_list : @RecordLayoutcnf_list CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProplist : @RecordLayoutSmtProplist CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S2 : @RecordLayoutAnonymous_smt_lang_S2 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_S1 : @RecordLayoutAnonymous_smt_lang_S1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutSmtProp : @RecordLayoutSmtProp CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutAnonymous_smt_lang_U1 : @RecordLayoutAnonymous_smt_lang_U1 CEnv cnf_trans_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
