From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.Applications_human.mergeablelist Require Export sll_project_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.mergeablelist.sll_project_lib.
Module Export ProgramPredicates := sll_project_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module sllb2array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sllb";  *  * u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sllb";  *  * u32], u32)%ctype
  (fun '((_ as box), (_ as out_array)) =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sllb_sll box l )
  **  ((out_array) # Ptr  |->_)))
  (fun '((_ as box), (_ as out_array)) retval =>
  (EX (arr_ret: Z) ,
  (sllb_sll box l )
  **  ((out_array) # Ptr  |-> arr_ret)
  **  (UIntArray.full_shape arr_ret ((@Zlength Z) (l)) )))
  F.
End WithCEnv.
End sllb2array.
Module sll2array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sll";  *  * u32], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sll";  *  * u32], u32)%ctype
  (fun '((_ as head), (_ as out_array)) =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll head l )
  **  ((out_array) # Ptr  |->_)))
  (fun '((_ as head), (_ as out_array)) retval =>
  (EX (arr_ret: Z) ,
  (sll head l )
  **  ((out_array) # Ptr  |-> arr_ret)
  **  (UIntArray.full_shape arr_ret ((@Zlength Z) (l)) )))
  F.
End WithCEnv.
End sll2array.
Module new_uint_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32],  * u32)%ctype :=
  fun F =>
ALL (n0: Z),
HoareFun ([u32],  * u32)%ctype
  (fun n =>
  (“ (n = n0) ”
  &&  emp))
  (fun n retval =>
  ((UIntArray.undef_seg retval 0 n0 )))
  F.
End WithCEnv.
End new_uint_array.
Module sll_length.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sll"], u32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sll"], u32)%ctype
  (fun head =>
  (“ (((@Zlength Z) (l)) <= INT_MAX) ”
  &&  (sll head l )))
  (fun head retval =>
  (“ (retval = ((@Zlength Z) (l))) ”
  &&  (sll head l )))
  F.
End WithCEnv.
End sll_length.
Module app_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sllb";  * struct "sllb"],  * struct "sllb")%ctype :=
  fun F =>
ALL (l1: (@list Z)),
ALL (l2: (@list Z)),
HoareFun ([ * struct "sllb";  * struct "sllb"],  * struct "sllb")%ctype
  (fun '((_ as b1), (_ as b2)) =>
  ((sllb b1 l1 )
  **  (sllb b2 l2 )))
  (fun '((_ as b1), (_ as b2)) retval =>
  ((sllb retval ((@app Z) (l1) (l2)) )))
  F.
End WithCEnv.
End app_list_box.
Module free_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sllb"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sllb"], void)%ctype
  (fun box =>
  ((sllb box l )))
  (fun box (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_list_box.
Module free_sllb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sllb"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "sllb"], void)%ctype
  (fun p =>
  (EX (x: Z)  (y: Z) ,
  ((&(((RE_const (p) (FET_struct "sllb"))) ->ₛ "head")) # Ptr  |-> x)
  **  ((&(((RE_const (p) (FET_struct "sllb"))) ->ₛ "ptail")) # Ptr  |-> y)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_sllb.
Module map_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sllb"; u32],  * struct "sllb")%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sllb"; u32],  * struct "sllb")%ctype
  (fun '((_ as box), (_ as x)) =>
  ((sllb_sll box l )))
  (fun '((_ as box), (_ as x)) retval =>
  ((sllb_sll retval (map_mult (x) (l)) )))
  F.
End WithCEnv.
End map_list_box.
Module cons_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32;  * struct "sllb"],  * struct "sllb")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (pt: Z),
HoareFun ([u32;  * struct "sllb"],  * struct "sllb")%ctype
  (fun '((_ as data), (_ as box)) =>
(orp
  (“ (box <> 0) ”
  &&  “ (pt = &(((RE_const (box) (FET_struct "sllb"))) ->ₛ "head")) ”
  &&  “ (l = (@nil Z)) ”
  &&  ((&(((RE_const (box) (FET_struct "sllb"))) ->ₛ "ptail")) # Ptr  |-> pt)
  **  (sllbseg &(((RE_const (box) (FET_struct "sllb"))) ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0))
  (“ (box <> 0) ”
  &&  “ (pt <> &(((RE_const (box) (FET_struct "sllb"))) ->ₛ "head")) ”
  &&  “ (l <> (@nil Z)) ”
  &&  ((&(((RE_const (box) (FET_struct "sllb"))) ->ₛ "ptail")) # Ptr  |-> pt)
  **  (sllbseg &(((RE_const (box) (FET_struct "sllb"))) ->ₛ "head") pt l )
  **  ((pt) # Ptr  |-> 0))))
  (fun '((_ as data), (_ as box)) retval =>
  (EX (pt_new: Z) ,
  “ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "sllb"))) ->ₛ "ptail")) # Ptr  |-> pt_new)
  **  (sllbseg &(((RE_const (retval) (FET_struct "sllb"))) ->ₛ "head") pt_new ((@cons Z) (data) (l)) )
  **  ((pt_new) # Ptr  |-> 0)))
  F.
End WithCEnv.
End cons_list_box.
Module nil_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "sllb")%ctype :=
  fun F =>
HoareFun ([],  * struct "sllb")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "sllb"))) ->ₛ "head")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "sllb"))) ->ₛ "ptail")) # Ptr  |-> &(((RE_const (retval) (FET_struct "sllb"))) ->ₛ "head"))))
  F.
End WithCEnv.
End nil_list_box.
Module new_sllb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "sllb")%ctype :=
  fun F =>
HoareFun ([],  * struct "sllb")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "sllb"))) ->ₛ "head")) # Ptr  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "sllb"))) ->ₛ "ptail")) # Ptr  |-> 0)))
  F.
End WithCEnv.
End new_sllb.
Module map_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sll"; u32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sll"; u32], void)%ctype
  (fun '((_ as head), (_ as x)) =>
  ((sll head l )))
  (fun '((_ as head), (_ as x)) (_ : unit) =>
  ((sll head (map_mult (x) (l)) )))
  F.
End WithCEnv.
End map_list.
Module free_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sll"], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * struct "sll"], void)%ctype
  (fun head =>
  ((sll head l )))
  (fun head (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_list.
Module free_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "sll"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "sll"], void)%ctype
  (fun p =>
  (EX (d: Z)  (n: Z) ,
  ((&(((RE_const (p) (FET_struct "sll"))) ->ₛ "data")) # UInt  |-> d)
  **  ((&(((RE_const (p) (FET_struct "sll"))) ->ₛ "next")) # Ptr  |-> n)))
  (fun p (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_list_node.
Module cons_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([u32;  * struct "sll"],  * struct "sll")%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (pt: Z),
HoareFun ([u32;  * struct "sll"],  * struct "sll")%ctype
  (fun '((_ as data), (_ as next)) =>
  ((sll_pt next pt l )))
  (fun '((_ as data), (_ as next)) retval =>
(orp
  (EX (pt_new: Z) ,
  “ (l <> (@nil Z)) ”
  &&  “ (pt_new = pt) ”
  &&  (sll_pt retval pt_new ((@cons Z) (data) (l)) ))
  (EX (pt_new_2: Z) ,
  “ (l = (@nil Z)) ”
  &&  “ (pt_new_2 = &(((RE_const (retval) (FET_struct "sll"))) ->ₛ "next")) ”
  &&  (sll_pt retval pt_new_2 ((@cons Z) (data) (l)) ))))
  F.
End WithCEnv.
End cons_list.
Module new_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "sll")%ctype :=
  fun F =>
HoareFun ([],  * struct "sll")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "sll"))) ->ₛ "data")) # UInt  |-> 0)
  **  ((&(((RE_const (retval) (FET_struct "sll"))) ->ₛ "next")) # Ptr  |-> 0)))
  F.
End WithCEnv.
End new_list_node.
Module nil_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "sll")%ctype :=
  fun F =>
HoareFun ([],  * struct "sll")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  ((sll retval (@nil Z) )))
  F.
End WithCEnv.
End nil_list.
End Specs.

Module FnPtrSpec.
Module sllb2array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sllb2array" ) ) Specs.sllb2array.default.
End WithCEnv.
End sllb2array.
Module sll2array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sll2array" ) ) Specs.sll2array.default.
End WithCEnv.
End sll2array.
Module new_uint_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "new_uint_array" ) ) Specs.new_uint_array.default.
End WithCEnv.
End new_uint_array.
Module sll_length.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sll_length" ) ) Specs.sll_length.default.
End WithCEnv.
End sll_length.
Module app_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "app_list_box" ) ) Specs.app_list_box.default.
End WithCEnv.
End app_list_box.
Module free_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_box" ) ) Specs.free_list_box.default.
End WithCEnv.
End free_list_box.
Module free_sllb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_sllb" ) ) Specs.free_sllb.default.
End WithCEnv.
End free_sllb.
Module map_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "map_list_box" ) ) Specs.map_list_box.default.
End WithCEnv.
End map_list_box.
Module cons_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cons_list_box" ) ) Specs.cons_list_box.default.
End WithCEnv.
End cons_list_box.
Module nil_list_box.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "nil_list_box" ) ) Specs.nil_list_box.default.
End WithCEnv.
End nil_list_box.
Module new_sllb.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "new_sllb" ) ) Specs.new_sllb.default.
End WithCEnv.
End new_sllb.
Module map_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "map_list" ) ) Specs.map_list.default.
End WithCEnv.
End map_list.
Module free_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list" ) ) Specs.free_list.default.
End WithCEnv.
End free_list.
Module free_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_list_node" ) ) Specs.free_list_node.default.
End WithCEnv.
End free_list_node.
Module cons_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cons_list" ) ) Specs.cons_list.default.
End WithCEnv.
End cons_list.
Module new_list_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "new_list_node" ) ) Specs.new_list_node.default.
End WithCEnv.
End new_list_node.
Module nil_list.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "nil_list" ) ) Specs.nil_list.default.
End WithCEnv.
End nil_list.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutsllb : @RecordLayoutsllb CEnv sll_project_c_program.ProgramArch.pointer_model}.
Context {layout_RecordLayoutsll : @RecordLayoutsll CEnv sll_project_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
