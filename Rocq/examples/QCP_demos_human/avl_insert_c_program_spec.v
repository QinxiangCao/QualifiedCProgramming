From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export avl_insert_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_human.avl_shape.
Module Export ProgramPredicates := avl_insert_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module insert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "tree"; i32; i32], void)%ctype :=
  fun F =>
HoareFun ([ *  * struct "tree"; i32; i32], void)%ctype
  (fun '((_ as p), ((_ as key), (_ as value))) =>
  (EX (p_v: Z) ,
  ((p) # Ptr  |-> p_v)
  **  (store_tree_shape p_v )))
  (fun '((_ as p), ((_ as key), (_ as value))) (_ : unit) =>
  (EX (p_v_2: Z) ,
  ((p) # Ptr  |-> p_v_2)
  **  (store_tree_shape p_v_2 )))
  F.
End WithCEnv.
End insert.
Module balance.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ *  * struct "tree"], void)%ctype :=
  fun F =>
HoareFun ([ *  * struct "tree"], void)%ctype
  (fun p =>
  (EX (p_v: Z) ,
  ((p) # Ptr  |-> p_v)
  **  (store_tree_shape p_v )))
  (fun p (_ : unit) =>
  (EX (p_v_2: Z) ,
  ((p) # Ptr  |-> p_v_2)
  **  (store_tree_shape p_v_2 )))
  F.
End WithCEnv.
End balance.
Module balance_factor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"], i32)%ctype :=
  fun F =>
HoareFun ([ * struct "tree"], i32)%ctype
  (fun root =>
  ((store_tree_shape root )))
  (fun root retval =>
(orp
  (“ (retval = 0) ”
  &&  (store_tree_shape root ))
(orp
  (EX (k: Z)  (v: Z)  (h: Z)  (l: Z)  (r: Z) ,
  “ (retval >= 0) ”
  &&  “ (root <> 0) ”
  &&  (single_tree_node root k v h l r )
  **  (store_non_empty_tree l )
  **  (store_tree_shape r ))
(orp
  (EX (k_2: Z)  (v_2: Z)  (h_2: Z)  (l_2: Z)  (r_2: Z) ,
  “ (retval <= 0) ”
  &&  “ (root <> 0) ”
  &&  (single_tree_node root k_2 v_2 h_2 l_2 r_2 )
  **  (store_tree_shape l_2 )
  **  (store_non_empty_tree r_2 ))
  (EX (k_3: Z)  (v_3: Z)  (h_3: Z)  (l_3: Z)  (r_3: Z)  (x: Z) ,
  “ (retval = x) ”
  &&  “ (root <> 0) ”
  &&  (single_tree_node root k_3 v_3 h_3 l_3 r_3 )
  **  (store_non_empty_tree l_3 )
  **  (store_non_empty_tree r_3 ))))))
  F.
End WithCEnv.
End balance_factor.
Module rotateLR.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"],  * struct "tree")%ctype :=
  fun F =>
ALL (k: Z),
ALL (v: Z),
ALL (h: Z),
ALL (l: Z),
ALL (r: Z),
ALL (k1: Z),
ALL (v1: Z),
ALL (h1: Z),
ALL (l1: Z),
ALL (r1: Z),
HoareFun ([ * struct "tree"],  * struct "tree")%ctype
  (fun root =>
  (“ (root <> 0) ”
  &&  “ (l <> 0) ”
  &&  (single_tree_node root k v h l r )
  **  (single_tree_node l k1 v1 h1 l1 r1 )
  **  (store_tree_shape r )
  **  (store_tree_shape l1 )
  **  (store_non_empty_tree r1 )))
  (fun root retval =>
  (“ (retval = r1) ”
  &&  (store_non_empty_tree r1 )))
  F.
End WithCEnv.
End rotateLR.
Module rotateRL.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"],  * struct "tree")%ctype :=
  fun F =>
ALL (k: Z),
ALL (v: Z),
ALL (h: Z),
ALL (l: Z),
ALL (r: Z),
ALL (k1: Z),
ALL (v1: Z),
ALL (h1: Z),
ALL (l1: Z),
ALL (r1: Z),
HoareFun ([ * struct "tree"],  * struct "tree")%ctype
  (fun root =>
  (“ (root <> 0) ”
  &&  “ (r <> 0) ”
  &&  (single_tree_node root k v h l r )
  **  (single_tree_node r k1 v1 h1 l1 r1 )
  **  (store_tree_shape l )
  **  (store_non_empty_tree l1 )
  **  (store_tree_shape r1 )))
  (fun root retval =>
  (“ (retval = l1) ”
  &&  (store_non_empty_tree l1 )))
  F.
End WithCEnv.
End rotateRL.
Module rotateL.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"],  * struct "tree")%ctype :=
  fun F =>
ALL (l: Z),
ALL (r: Z),
ALL (k: Z),
ALL (v: Z),
ALL (h: Z),
HoareFun ([ * struct "tree"],  * struct "tree")%ctype
  (fun root =>
  (“ (root <> 0) ”
  &&  (single_tree_node root k v h l r )
  **  (store_tree_shape l )
  **  (store_non_empty_tree r )))
  (fun root retval =>
  (“ (retval = r) ”
  &&  (store_non_empty_tree r )))
  F.
End WithCEnv.
End rotateL.
Module rotateR.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"],  * struct "tree")%ctype :=
  fun F =>
ALL (l: Z),
ALL (r: Z),
ALL (k: Z),
ALL (v: Z),
ALL (h: Z),
HoareFun ([ * struct "tree"],  * struct "tree")%ctype
  (fun root =>
  (“ (root <> 0) ”
  &&  (single_tree_node root k v h l r )
  **  (store_non_empty_tree l )
  **  (store_tree_shape r )))
  (fun root retval =>
  (“ (retval = l) ”
  &&  (store_non_empty_tree l )))
  F.
End WithCEnv.
End rotateR.
Module update_height.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "tree"], void)%ctype :=
  fun F =>
HoareFun ([ * struct "tree"], void)%ctype
  (fun root =>
  ((store_non_empty_tree root )))
  (fun root (_ : unit) =>
  ((store_non_empty_tree root )))
  F.
End WithCEnv.
End update_height.
Module malloc_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([],  * struct "tree")%ctype :=
  fun F =>
HoareFun ([],  * struct "tree")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "key")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "height")) # UChar  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "value")) # Int  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "lchild")) # Ptr  |->_)
  **  ((&(((RE_const (retval) (FET_struct "tree"))) ->ₛ "rchild")) # Ptr  |->_)))
  F.
End WithCEnv.
End malloc_tree_node.
End Specs.

Module FnPtrSpec.
Module insert.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "insert" ) ) Specs.insert.default.
End WithCEnv.
End insert.
Module balance.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "balance" ) ) Specs.balance.default.
End WithCEnv.
End balance.
Module balance_factor.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "balance_factor" ) ) Specs.balance_factor.default.
End WithCEnv.
End balance_factor.
Module rotateLR.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rotateLR" ) ) Specs.rotateLR.default.
End WithCEnv.
End rotateLR.
Module rotateRL.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rotateRL" ) ) Specs.rotateRL.default.
End WithCEnv.
End rotateRL.
Module rotateL.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rotateL" ) ) Specs.rotateL.default.
End WithCEnv.
End rotateL.
Module rotateR.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "rotateR" ) ) Specs.rotateR.default.
End WithCEnv.
End rotateR.
Module update_height.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "update_height" ) ) Specs.update_height.default.
End WithCEnv.
End update_height.
Module malloc_tree_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_tree_node" ) ) Specs.malloc_tree_node.default.
End WithCEnv.
End malloc_tree_node.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayouttree : @RecordLayouttree CEnv avl_insert_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
