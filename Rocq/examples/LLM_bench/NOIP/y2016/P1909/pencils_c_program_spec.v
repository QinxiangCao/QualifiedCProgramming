From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2016.P1909 Require Export pencils_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P1909.pencils_lib.
Module Export ProgramPredicates := pencils_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module buy_pencils.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as q1), ((_ as p1), ((_ as q2), ((_ as p2), ((_ as q3), (_ as p3))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= q1) ”
  &&  “ (q1 <= 10000) ”
  &&  “ (1 <= p1) ”
  &&  “ (p1 <= 10000) ”
  &&  “ (1 <= q2) ”
  &&  “ (q2 <= 10000) ”
  &&  “ (1 <= p2) ”
  &&  “ (p2 <= 10000) ”
  &&  “ (1 <= q3) ”
  &&  “ (q3 <= 10000) ”
  &&  “ (1 <= p3) ”
  &&  “ (p3 <= 10000) ”
  &&  emp))
  (fun '((_ as n), ((_ as q1), ((_ as p1), ((_ as q2), ((_ as p2), ((_ as q3), (_ as p3))))))) retval =>
  (“ (BuyingPencils n q1 p1 q2 p2 q3 p3 retval ) ”
  &&  emp))
  F.
End WithCEnv.
End buy_pencils.
Module package_cost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as n), ((_ as quantity), (_ as price))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ (1 <= quantity) ”
  &&  “ (quantity <= 10000) ”
  &&  “ (1 <= price) ”
  &&  “ (price <= 10000) ”
  &&  emp))
  (fun '((_ as n), ((_ as quantity), (_ as price))) retval =>
  (“ (PackageMinimum n quantity price retval ) ”
  &&  emp))
  F.
End WithCEnv.
End package_cost.
End Specs.

Module FnPtrSpec.
Module buy_pencils.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "buy_pencils" ) ) Specs.buy_pencils.default.
End WithCEnv.
End buy_pencils.
Module package_cost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "package_cost" ) ) Specs.package_cost.default.
End WithCEnv.
End package_cost.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
