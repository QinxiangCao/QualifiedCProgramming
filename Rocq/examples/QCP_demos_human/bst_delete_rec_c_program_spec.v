From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export bst_delete_rec_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_lib.
Import get_right_most.
Module Export ProgramPredicates := bst_delete_rec_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec_c_program.ProgramArch.pointer_model}.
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
  **  (store_tree b_v_2 (tree_delete (x) (tr)) )))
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
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"],  * struct "tree")%ctype :=
  fun F =>
ALL (tr: tree),
HoareFun ([ * struct "tree"],  * struct "tree")%ctype
  (fun t =>
  (“ (t <> 0) ”
  &&  (store_tree t tr )))
  (fun t retval =>
  (EX (pt_2: partial_tree)  (tr_ret_left: tree)  (retval_value: Z)  (retval_key: Z)  (retval_right: Z)  (retval_left: Z) ,
  “ (retval <> 0) ”
  &&  “ forall (tr_ret_right : tree), ((tree_pre_merge (tr) (tr_ret_right)) = (combine_tree (pt_2) ((make_tree (tr_ret_left) (retval_key) (retval_value) (tr_ret_right))))) ”
  &&  “ (retval_right = 0) ”
  &&  “ (INT_MIN <= retval_key) ”
  &&  “ (retval_key <= INT_MAX) ”
  &&  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> retval_value)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> retval_key)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> retval_right)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> retval_left)
  **  (store_tree retval_left tr_ret_left )
  **  (store_pt retval t pt_2 )))
  F.
End WithCEnv.
End get_pre.
Module free_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec_c_program.ProgramArch.pointer_model}.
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
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "delete" ) ) Specs.delete.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "delete" ) ) Specs.delete.high_level_spec.
End WithCEnv.
End delete.
Module get_pre.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "get_pre" ) ) Specs.get_pre.default.
End WithCEnv.
End get_pre.
Module free_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_tree_node" ) ) Specs.free_tree_node.default.
End WithCEnv.
End free_tree_node.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_delete_rec_c_program.ProgramArch.pointer_model}.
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
  **  (store_tree b_v_2 (tree_delete (x) (tr)) )))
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
