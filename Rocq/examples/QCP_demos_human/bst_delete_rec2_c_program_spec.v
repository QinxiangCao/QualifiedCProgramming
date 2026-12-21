From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export bst_delete_rec2_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_lib.
Import get_right_most.
Module Export ProgramPredicates := bst_delete_rec2_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec2_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * struct "tree"; i32], void)%ctype :=
  fun F =>
ALL (tr: tree),
HoareFun ([ *  * struct "tree"; i32], void)%ctype
  (fun '((_ as b), (_ as x)) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v tr )))
  (fun '((_ as b), (_ as x)) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (tr)) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ *  * struct "tree"; i32], void)%ctype :=
  fun F =>
ALL (m: mapping),
HoareFun ([ *  * struct "tree"; i32], void)%ctype
  (fun '((_ as b), (_ as x)) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (Bst.store_map b_v m )))
  (fun '((_ as b), (_ as x)) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_delete (x) (m)) )))
  F.
End WithCEnv.
End delete.
Module get_pre.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec2_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "tree"],  *  * struct "tree")%ctype :=
  fun F =>
ALL (t_left: tree),
ALL (t_key: Z),
ALL (t_value: Z),
ALL (t_right: tree),
HoareFun ([ *  * struct "tree"],  *  * struct "tree")%ctype
  (fun t =>
  (EX (t_v: Z)  (t_v_left: Z)  (t_v_right: Z) ,
  “ (t_v <> 0) ”
  &&  “ (INT_MIN <= t_key) ”
  &&  “ (t_key <= INT_MAX) ”
  &&  ((t) # Ptr  |-> t_v)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> t_key)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> t_value)
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> t_v_left)
  **  (store_tree t_v_left t_left )
  **  ((&(((RE_const (t_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> t_v_right)
  **  (store_tree t_v_right t_right )))
  (fun t retval =>
  (EX (t_pt: partial_tree)  (ret_left: tree)  (retval_v: Z)  (retval_v_key: Z)  (retval_v_value: Z)  (retval_v_right: Z)  (retval_v_left: Z) ,
  “ (retval_v <> 0) ”
  &&  “ (INT_MIN <= retval_v_key) ”
  &&  “ (retval_v_key <= INT_MAX) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(k) ) = retval_v_key) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(v) ) = retval_v_value) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(pt) ) = t_pt) ”
  &&  “ (((find_pre (t_left) (t_key) (t_value) (t_right)).(l_tree) ) = ret_left) ”
  &&  “ (retval_v_right = 0) ”
  &&  ((retval) # Ptr  |-> retval_v)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_v_key)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_v_value)
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_v_right)
  **  (store_ptb retval t t_pt )
  **  ((&(((RE_const (retval_v) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_v_left)
  **  (store_tree retval_v_left ret_left )))
  F.
End WithCEnv.
End get_pre.
Module free_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec2_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "tree"], void)%ctype
  (fun b =>
  (EX (k_2: Z)  (v_2: Z)  (l: Z)  (r: Z) ,
  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k_2)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v_2)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> l)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> r)))
  (fun b (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_tree_node.
End Specs.

Module FnPtrSpec.
Module delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec2_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "delete" ) ) Specs.delete.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "delete" ) ) Specs.delete.high_level_spec.
End WithCEnv.
End delete.
Module get_pre.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec2_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "get_pre" ) ) Specs.get_pre.default.
End WithCEnv.
End get_pre.
Module free_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec2_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_tree_node" ) ) Specs.free_tree_node.default.
End WithCEnv.
End free_tree_node.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec2_c_program.ProgramArch.pointer_model}.
Definition delete_sig : FuncSig := ([ *  * struct "tree"; i32], void)%ctype.

Definition delete_low_level_spec : naive_C_Rules.Spec delete_sig :=
  fun F =>
ALL (tr: tree),
HoareFun ([ *  * struct "tree"; i32], void)%ctype
  (fun '((_ as b), (_ as x)) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v tr )))
  (fun '((_ as b), (_ as x)) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 (tree_delete' (x) (tr)) )))
  F.

Definition delete_high_level_spec : naive_C_Rules.Spec delete_sig :=
  fun F =>
ALL (m: mapping),
HoareFun ([ *  * struct "tree"; i32], void)%ctype
  (fun '((_ as b), (_ as x)) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (Bst.store_map b_v m )))
  (fun '((_ as b), (_ as x)) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_delete (x) (m)) )))
  F.

End NamedFunctionSpecs.
