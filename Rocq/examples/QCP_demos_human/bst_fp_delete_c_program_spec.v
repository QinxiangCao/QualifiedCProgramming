From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export bst_fp_delete_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.bst_fp_lib.
Module Export ProgramPredicates := bst_fp_delete_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module Delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_delete_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * struct "tree"; i32], void)%ctype :=
  fun F =>
ALL (tr: tree),
HoareFun ([ *  * struct "tree"; i32], void)%ctype
  (fun '((_ as b), (_ as x)) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )))
  (fun '((_ as b), (_ as x)) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )))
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
End Delete.
Module replace_min.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_delete_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "tree";  * struct "tree"], void)%ctype :=
  fun F =>
ALL (tr: tree),
ALL (k: Z),
ALL (v: Z),
HoareFun ([ *  * struct "tree";  * struct "tree"], void)%ctype
  (fun '((_ as b), (_ as ptr)) =>
  (EX (b_v: Z) ,
  “ (ptr <> 0) ”
  &&  “ (INT_MIN <= k) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b_v <> 0) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v ptr tr )))
  (fun '((_ as b), (_ as ptr)) (_ : unit) =>
  (EX (ptr_key: Z)  (ptr_value: Z)  (b_v_2: Z) ,
  “ (ptr_key = (min_key (k) (tr))) ”
  &&  “ (ptr_value = (min_value (v) (tr))) ”
  &&  “ (INT_MIN <= ptr_key) ”
  &&  “ (ptr_key <= INT_MAX) ”
  &&  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> ptr_key)
  **  ((&(((RE_const (ptr) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> ptr_value)
  **  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 ptr (delete_min (tr)) )))
  F.
End WithCEnv.
End replace_min.
Module free_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_delete_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "tree"], void)%ctype
  (fun b =>
  (EX (k: Z)  (v: Z)  (f: Z)  (l: Z)  (r: Z) ,
  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "key")) # Int  |-> k)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "value")) # Int  |-> v)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "father")) # Ptr  |-> f)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "left")) # Ptr  |-> l)
  **  ((&(((RE_const (b) (FET_struct "tree"))) ->ₛ "right")) # Ptr  |-> r)))
  (fun b (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_tree_node.
End Specs.

Module FnPtrSpec.
Module Delete.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_delete_c_program.ProgramArch.pointer_model}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "Delete" ) ) Specs.Delete.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "Delete" ) ) Specs.Delete.high_level_spec.
End WithCEnv.
End Delete.
Module replace_min.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_delete_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "replace_min" ) ) Specs.replace_min.default.
End WithCEnv.
End replace_min.
Module free_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_delete_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_tree_node" ) ) Specs.free_tree_node.default.
End WithCEnv.
End free_tree_node.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv bst_fp_delete_c_program.ProgramArch.pointer_model}.
Definition Delete_sig : FuncSig := ([ *  * struct "tree"; i32], void)%ctype.

Definition Delete_low_level_spec : naive_C_Rules.Spec Delete_sig :=
  fun F =>
ALL (tr: tree),
HoareFun ([ *  * struct "tree"; i32], void)%ctype
  (fun '((_ as b), (_ as x)) =>
  (EX (b_v: Z) ,
  “ (INT_MIN <= x) ”
  &&  “ (x <= INT_MAX) ”
  &&  ((b) # Ptr  |-> b_v)
  **  (store_tree b_v 0 tr )))
  (fun '((_ as b), (_ as x)) (_ : unit) =>
  (EX (b_v_2: Z) ,
  ((b) # Ptr  |-> b_v_2)
  **  (store_tree b_v_2 0 (tree_delete (x) (tr)) )))
  F.

Definition Delete_high_level_spec : naive_C_Rules.Spec Delete_sig :=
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
