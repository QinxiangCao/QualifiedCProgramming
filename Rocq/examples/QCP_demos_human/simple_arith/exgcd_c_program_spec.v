From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human.simple_arith Require Export exgcd_c_program.
Import naive_C_Rules.
Module Export ProgramPredicates := exgcd_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module exgcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition Proof : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
(orp
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  “ (b = 0) ”
  &&  “ ((Zabs (x_v)) <= 1) ”
  &&  “ (y_v = 0) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v))
(orp
  (EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) = 0) ”
  &&  “ (x_v_2 = 0) ”
  &&  “ ((Zabs (y_v_2)) <= 1) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2))
  (EX (x_v_3: Z)  (y_v_3: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_3 ) + (b * y_v_3 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) <> 0) ”
  &&  “ ((Zabs (x_v_3)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v_3)) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  ((x) # Int  |-> x_v_3)
  **  ((y) # Int  |-> y_v_3)))))
  F.
Definition Inter : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  F.
End WithCEnv.
End exgcd.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ (INT_MIN < x) ”
  &&  “ (x <= INT_MAX) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Zabs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End abs.
End Specs.

Module FnPtrSpec.
Module exgcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition Proof : Assertion :=
  func_ptr_spec ( &( "exgcd" ) ) Specs.exgcd.Proof.
Definition Inter : Assertion :=
  func_ptr_spec ( &( "exgcd" ) ) Specs.exgcd.Inter.
End WithCEnv.
End exgcd.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "abs" ) ) Specs.abs.default.
End WithCEnv.
End abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition exgcd_sig : FuncSig := ([i32; i32;  * i32;  * i32], i32)%ctype.

Definition exgcd_Proof : naive_C_Rules.Spec exgcd_sig :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
(orp
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  “ (b = 0) ”
  &&  “ ((Zabs (x_v)) <= 1) ”
  &&  “ (y_v = 0) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v))
(orp
  (EX (x_v_2: Z)  (y_v_2: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_2 ) + (b * y_v_2 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) = 0) ”
  &&  “ (x_v_2 = 0) ”
  &&  “ ((Zabs (y_v_2)) <= 1) ”
  &&  ((x) # Int  |-> x_v_2)
  **  ((y) # Int  |-> y_v_2))
  (EX (x_v_3: Z)  (y_v_3: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v_3 ) + (b * y_v_3 ) ) = (Zgcd (a) (b))) ”
  &&  “ (b <> 0) ”
  &&  “ ((a % ( b ) ) <> 0) ”
  &&  “ ((Zabs (x_v_3)) <= ((Zabs (b)) ÷ (Zgcd (a) (b)) )) ”
  &&  “ ((Zabs (y_v_3)) <= ((Zabs (a)) ÷ (Zgcd (a) (b)) )) ”
  &&  ((x) # Int  |-> x_v_3)
  **  ((y) # Int  |-> y_v_3)))))
  F.

Definition exgcd_Inter : naive_C_Rules.Spec exgcd_sig :=
  fun F =>
HoareFun ([i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) =>
  (“ (INT_MIN < a) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (INT_MIN < b) ”
  &&  “ (b <= INT_MAX) ”
  &&  ((x) # Int  |->_)
  **  ((y) # Int  |->_)))
  (fun '((_ as a), ((_ as b), ((_ as x), (_ as y)))) retval =>
  (EX (x_v: Z)  (y_v: Z) ,
  “ (retval = (Zgcd (a) (b))) ”
  &&  “ (((a * x_v ) + (b * y_v ) ) = (Zgcd (a) (b))) ”
  &&  ((x) # Int  |-> x_v)
  **  ((y) # Int  |-> y_v)))
  F.

End NamedFunctionSpecs.
