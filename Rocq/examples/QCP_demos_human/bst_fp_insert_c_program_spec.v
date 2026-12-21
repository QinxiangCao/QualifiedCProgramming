From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export bst_fp_insert_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_fp_lib.
Module Export ProgramPredicates := bst_fp_insert_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module insert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_insert_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * struct "tree"; i32; i32], void)%ctype :=
  fun F =>
ALL (tr: tree),
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )))
  (fun '((_ as b), ((_ as x), (_ as value))) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_insert (x) (value) (tr)) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ *  * struct "tree"; i32; i32], void)%ctype :=
  fun F =>
ALL (m: mapping),
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (Bst.store_map b_v m )))
  (fun '((_ as b), ((_ as x), (_ as value))) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_insert (x) (value) (m)) )))
  F.
End WithCEnv.
End insert.
Module malloc_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "tree")%ctype :=
  fun F =>
HoareFun ([],  * struct "tree")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_tree_node.
End Specs.

Module FnPtrSpec.
Module insert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_insert_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "insert" ) ) Specs.insert.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "insert" ) ) Specs.insert.high_level_spec.
End WithCEnv.
End insert.
Module malloc_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_tree_node" ) ) Specs.malloc_tree_node.default.
End WithCEnv.
End malloc_tree_node.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_insert_c_program.ProgramArch.pointer_model}.
Definition insert_sig : FuncSig := ([ *  * struct "tree"; i32; i32], void)%ctype.

Definition insert_low_level_spec : naive_C_Rules.Spec insert_sig :=
  fun F =>
ALL (tr: tree),
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )))
  (fun '((_ as b), ((_ as x), (_ as value))) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_insert (x) (value) (tr)) )))
  F.

Definition insert_high_level_spec : naive_C_Rules.Spec insert_sig :=
  fun F =>
ALL (m: mapping),
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as b), ((_ as x), (_ as value))) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (Bst.store_map b_v m )))
  (fun '((_ as b), ((_ as x), (_ as value))) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (Bst.store_map b_v_2 (map_insert (x) (value) (m)) )))
  F.

End NamedFunctionSpecs.
