From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export swap_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := swap_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module swap_test2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (EX (x_v: Z) ,
  “ (x = y) ”
  &&  “ (x_v = 1) ”
  &&  ((x) # Int  |-> x_v)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (EX (y_v: Z) ,
  “ (y_v = 1) ”
  &&  ((y) # Int  |-> y_v)))
  F.
End WithCEnv.
End swap_test2.
Module swap_test1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as x), (_ as y)) =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (x <> y) ”
  &&  “ (x_v = 1) ”
  &&  “ (y_v = 2) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  (fun '((_ as x), (_ as y)) (_ : unit) =>
  (EX (y_v_2: Z)  (x_v_2: Z) ,
  “ (y_v_2 = 1) ”
  &&  “ (x_v_2 = 2) ”
  &&  ((y) # Int  |-> y_v_2)
  **  ((x) # Int  |-> x_v_2)))
  F.
End WithCEnv.
End swap_test1.
Module swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition neq : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as px), (_ as py)) =>
  (((px) # Int  |-> x)
  **  ((py) # Int  |-> y)))
  (fun '((_ as px), (_ as py)) (_ : unit) =>
  (((px) # Int  |-> y)
  **  ((py) # Int  |-> x)))
  F.
Definition eq : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (x: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as px), (_ as py)) =>
  (“ (px = py) ”
  &&  ((px) # Int  |-> x)))
  (fun '((_ as px), (_ as py)) (_ : unit) =>
  (((px) # Int  |-> x)))
  F.
End WithCEnv.
End swap.
End Specs.

Module FnPtrSpec.
Module swap_test2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_test2" ) ) Specs.swap_test2.default.
End WithCEnv.
End swap_test2.
Module swap_test1.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_test1" ) ) Specs.swap_test1.default.
End WithCEnv.
End swap_test1.
Module swap.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition neq : Assertion :=
  func_ptr_spec ( &( "swap" ) ) Specs.swap.neq.
Definition eq : Assertion :=
  func_ptr_spec ( &( "swap" ) ) Specs.swap.eq.
End WithCEnv.
End swap.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
