From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_tutorial Require Export func_ptr_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := func_ptr_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module add_two_cell_framed.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (x: Z),
ALL (y: Z),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as p), (_ as q)) =>
((  “ (x <= (INT_MAX - 2 )) ”
  &&  ((p) # Int  |-> x)
  **  ((q) # Int  |-> y)
&&
(func_ptr_spec ( &( "inc_cell" ) ) (fun F_2 =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F_2)))))
  (fun '((_ as p), (_ as q)) (_ : unit) =>
  (((p) # Int  |-> (x + 2 ))
  **  ((q) # Int  |-> y)))
  F.
End WithCEnv.
End add_two_cell_framed.
Module apply_twice_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * (fn ( * i32) void)], void)%ctype :=
  fun F =>
ALL (x: Z),
HoareFun ([ * i32;  * (fn ( * i32) void)], void)%ctype
  (fun '((_ as p), (_ as step)) =>
((  “ (x <= (INT_MAX - 2 )) ”
  &&  ((p) # Int  |-> x)
&&
(func_ptr_spec step (fun F_2 =>
ALL (v: Z),
HoareFun ([ * i32], void)%ctype
  (fun cell =>
  (“ (v < INT_MAX) ”
  &&  ((cell) # Int  |-> v)))
  (fun cell (_ : unit) =>
  (((cell) # Int  |-> (v + 1 ))))
  F_2)))))
  (fun '((_ as p), (_ as step)) (_ : unit) =>
  (((p) # Int  |-> (x + 2 ))))
  F.
End WithCEnv.
End apply_twice_cell.
Module inc_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (x: Z),
HoareFun ([ * i32], void)%ctype
  (fun p =>
  (“ (x < INT_MAX) ”
  &&  ((p) # Int  |-> x)))
  (fun p (_ : unit) =>
  (((p) # Int  |-> (x + 1 ))))
  F.
End WithCEnv.
End inc_cell.
Module add_two.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
((  “ (x <= (INT_MAX - 2 )) ”
  &&  emp
&&
(func_ptr_spec ( &( "inc" ) ) (fun F_2 =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval_2 =>
  (“ (retval_2 = (v + 1 )) ”
  &&  emp))
  F_2)))))
  (fun x retval =>
  (“ (retval = (x + 2 )) ”
  &&  emp))
  F.
End WithCEnv.
End add_two.
Module apply_twice.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * (fn (i32) i32)], i32)%ctype :=
  fun F =>
HoareFun ([i32;  * (fn (i32) i32)], i32)%ctype
  (fun '((_ as x), (_ as step)) =>
((  “ (x <= (INT_MAX - 2 )) ”
  &&  emp
&&
(func_ptr_spec step (fun F_2 =>
HoareFun ([i32], i32)%ctype
  (fun v =>
  (“ (v < INT_MAX) ”
  &&  emp))
  (fun v retval_2 =>
  (“ (retval_2 = (v + 1 )) ”
  &&  emp))
  F_2)))))
  (fun '((_ as x), (_ as step)) retval =>
  (“ (retval = (x + 2 )) ”
  &&  emp))
  F.
End WithCEnv.
End apply_twice.
Module inc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (x < INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (x + 1 )) ”
  &&  emp))
  F.
End WithCEnv.
End inc.
End Specs.

Module FnPtrSpec.
Module add_two_cell_framed.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add_two_cell_framed" ) ) Specs.add_two_cell_framed.default.
End WithCEnv.
End add_two_cell_framed.
Module apply_twice_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "apply_twice_cell" ) ) Specs.apply_twice_cell.default.
End WithCEnv.
End apply_twice_cell.
Module inc_cell.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "inc_cell" ) ) Specs.inc_cell.default.
End WithCEnv.
End inc_cell.
Module add_two.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "add_two" ) ) Specs.add_two.default.
End WithCEnv.
End add_two.
Module apply_twice.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "apply_twice" ) ) Specs.apply_twice.default.
End WithCEnv.
End apply_twice.
Module inc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "inc" ) ) Specs.inc.default.
End WithCEnv.
End inc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
