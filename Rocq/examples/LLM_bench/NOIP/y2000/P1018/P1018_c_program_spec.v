From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1018 Require Export P1018_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib.
Module Export ProgramPredicates := P1018_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module P1018.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * (CT_array ((CT_array (i32) (Some 40))) (Some 41));  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
ALL (initialAnswer: (@list Z)),
ALL (initialTable: (@list (@list (@list Z)))),
HoareFun ([ * i32; i32; i32;  * (CT_array ((CT_array (i32) (Some 40))) (Some 41));  * i32;  * i32], void)%ctype
  (fun '((_ as digits), ((_ as n), ((_ as k), ((_ as dp), ((_ as candidate), (_ as answer)))))) =>
  (“ (6 <= n) ”
  &&  “ (n <= 40) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 6) ”
  &&  “ (k < n) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray3.full dp 8 41 40 initialTable )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 initialAnswer )))
  (fun '((_ as digits), ((_ as n), ((_ as k), ((_ as dp), ((_ as candidate), (_ as answer)))))) (_ : unit) =>
  (EX (out: (@list Z))  (cubes: (@list (@list (@list Z)))) ,
  “ (MaximumProduct input (k + 1 ) n (BigValue (out)) ) ”
  &&  “ ((@Forall Z) (Z.le (0)) out ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) out ) ”
  &&  (IntArray.full digits n input )
  **  (IntArray3.full dp 8 41 40 cubes )
  **  (IntArray.full_shape candidate 40 )
  **  (IntArray.full answer 40 out )))
  F.
End WithCEnv.
End P1018.
Module greater_big.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (la: (@list Z)),
ALL (lb: (@list Z)),
HoareFun ([ * i32;  * i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ ((@Forall Z) (Z.le (0)) la ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) la ) ”
  &&  “ ((@Forall Z) (Z.le (0)) lb ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) lb ) ”
  &&  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb )))
  (fun '((_ as a), (_ as b)) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ((BigValue (la)) <= (BigValue (lb))) ”
  &&  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb ))
  (“ (retval = 1) ”
  &&  “ ((BigValue (la)) > (BigValue (lb))) ”
  &&  (IntArray.full a 40 la )
  **  (IntArray.full b 40 lb ))))
  F.
End WithCEnv.
End greater_big.
Module append_product.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
ALL (fac: (@list Z)),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as value), ((_ as factor), (_ as digit))) =>
  (“ (0 <= digit) ”
  &&  “ (digit <= 9) ”
  &&  “ ((@Forall Z) (Z.le (0)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) input ) ”
  &&  “ ((@Forall Z) (Z.le (0)) fac ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) fac ) ”
  &&  (IntArray.full value 40 input )
  **  (IntArray.full factor 40 fac )))
  (fun '((_ as value), ((_ as factor), (_ as digit))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ ((@Forall Z) (Z.le (0)) out ) ”
  &&  “ ((@Forall Z) (Z.ge (9)) out ) ”
  &&  “ ((BigValue (out)) = (((10 * (BigValue (input)) ) + (digit * (BigValue (fac)) ) ) % ( (Z.pow (10) (40)) ) )) ”
  &&  (IntArray.full value 40 out )
  **  (IntArray.full factor 40 fac )))
  F.
End WithCEnv.
End append_product.
Module copy_big.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
ALL (old: (@list Z)),
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as dst), (_ as src)) =>
  ((IntArray.full dst 40 old )
  **  (IntArray.full src 40 input )))
  (fun '((_ as dst), (_ as src)) (_ : unit) =>
  ((IntArray.full dst 40 input )
  **  (IntArray.full src 40 input )))
  F.
End WithCEnv.
End copy_big.
Module clear_big.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32], void)%ctype
  (fun a =>
  ((IntArray.full_shape a 40 )))
  (fun a (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ ((@Forall Z) (Z.eq (0)) out ) ”
  &&  (IntArray.full a 40 out )))
  F.
End WithCEnv.
End clear_big.
End Specs.

Module FnPtrSpec.
Module P1018.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "P1018" ) ) Specs.P1018.default.
End WithCEnv.
End P1018.
Module greater_big.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "greater_big" ) ) Specs.greater_big.default.
End WithCEnv.
End greater_big.
Module append_product.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "append_product" ) ) Specs.append_product.default.
End WithCEnv.
End append_product.
Module copy_big.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "copy_big" ) ) Specs.copy_big.default.
End WithCEnv.
End copy_big.
Module clear_big.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "clear_big" ) ) Specs.clear_big.default.
End WithCEnv.
End clear_big.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
