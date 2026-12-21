From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export pos_int_pair_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_tutorial.pos_int_pair_lib.
Module Export ProgramPredicates := pos_int_pair_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module swap2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  ((store_pos_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_pos_int_pair p y x )))
  F.
End WithCEnv.
End swap2.
Module swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  ((store_pos_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_pos_int_pair p y x )))
  F.
End WithCEnv.
End swap.
Module slow_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], void)%ctype
  (fun p =>
  (“ (x >= y) ”
  &&  (store_pos_int_pair p x y )))
  (fun p (_ : unit) =>
  ((store_pos_int_pair p (x - y ) 0 )))
  F.
End WithCEnv.
End slow_sub.
Module getx.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair"], i32)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * struct "int_pair"], i32)%ctype
  (fun p =>
  ((store_pos_int_pair p x y )))
  (fun p retval =>
  (“ (retval >= 0) ”
  &&  (store_pos_int_pair p x y )))
  F.
End WithCEnv.
End getx.
Module diffx2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair";  * struct "int_pair"], i32)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
ALL (qx: Z),
ALL (qy: Z),
HoareFun ([ * struct "int_pair";  * struct "int_pair"], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  ((store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (px - qx )) ”
  &&  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )))
  F.
End WithCEnv.
End diffx2.
Module diffx1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : naive_C_Rules.Spec ([ * struct "int_pair";  * struct "int_pair"], i32)%ctype :=
  fun F =>
ALL (px: Z),
ALL (py: Z),
ALL (qx: Z),
ALL (qy: Z),
HoareFun ([ * struct "int_pair";  * struct "int_pair"], i32)%ctype
  (fun '((_ as p), (_ as q)) =>
  ((store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )))
  (fun '((_ as p), (_ as q)) retval =>
  (“ (retval = (px - qx )) ”
  &&  (store_pos_int_pair p px py )
  **  (store_pos_int_pair q qx qy )))
  F.
End WithCEnv.
End diffx1.
End Specs.

Module FnPtrSpec.
Module swap2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap2" ) ) Specs.swap2.default.
End WithCEnv.
End swap2.
Module swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap" ) ) Specs.swap.default.
End WithCEnv.
End swap.
Module slow_sub.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "slow_sub" ) ) Specs.slow_sub.default.
End WithCEnv.
End slow_sub.
Module getx.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "getx" ) ) Specs.getx.default.
End WithCEnv.
End getx.
Module diffx2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "diffx2" ) ) Specs.diffx2.default.
End WithCEnv.
End diffx2.
Module diffx1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
Definition default : Assertion :=
  func_ptr_spec ( &( "diffx1" ) ) Specs.diffx1.default.
End WithCEnv.
End diffx1.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Context {layout_RecordLayoutint_pair : @RecordLayoutint_pair CEnv pos_int_pair_c_program.ProgramArch.pointer_model}.
End NamedFunctionSpecs.
