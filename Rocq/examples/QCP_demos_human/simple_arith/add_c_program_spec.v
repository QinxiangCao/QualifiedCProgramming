From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human.simple_arith Require Export add_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := add_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module add1_3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ *  * i32], void)%ctype :=
  fun F =>
ALL (v: Z),
HoareFun ([ *  * i32], void)%ctype
  (fun x =>
  (EX (x_v: Z) ,
  “ (INT_MIN <= v) ”
  &&  “ (v < INT_MAX) ”
  &&  ((x) # Ptr  |-> x_v)
  **  ((x_v) # Int  |-> v)))
  (fun x (_ : unit) =>
  (EX (x_v_2: Z)  (x_v_v: Z) ,
  “ (x_v_v = (v + 1 )) ”
  &&  ((x) # Ptr  |-> x_v_2)
  **  ((x_v_2) # Int  |-> x_v_v)))
  F.
End WithCEnv.
End add1_3.
Module add1_2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun x =>
  (“ (INT_MIN <= v) ”
  &&  “ (v < INT_MAX) ”
  &&  ((x) # Int  |-> v)))
  (fun x (_ : unit) =>
  (EX (x_v: Z) ,
  “ (x_v = (v + 1 )) ”
  &&  ((x) # Int  |-> x_v)))
  F.
End WithCEnv.
End add1_2.
Module add1_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN <= x) ”
  &&  “ (x < INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (x + 1 )) ”
  &&  emp))
  F.
End WithCEnv.
End add1_1.
Module slow_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (x + y )) ”
  &&  emp))
  F.
End WithCEnv.
End slow_add.
Module add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 100) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 100) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (x + y )) ”
  &&  emp))
  F.
End WithCEnv.
End add.
End Specs.

Module FnPtrSpec.
Module add1_3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add1_3" ) ) Specs.add1_3.default.
End WithCEnv.
End add1_3.
Module add1_2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add1_2" ) ) Specs.add1_2.default.
End WithCEnv.
End add1_2.
Module add1_1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add1_1" ) ) Specs.add1_1.default.
End WithCEnv.
End add1_1.
Module slow_add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "slow_add" ) ) Specs.slow_add.default.
End WithCEnv.
End slow_add.
Module add.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add" ) ) Specs.add.default.
End WithCEnv.
End add.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
