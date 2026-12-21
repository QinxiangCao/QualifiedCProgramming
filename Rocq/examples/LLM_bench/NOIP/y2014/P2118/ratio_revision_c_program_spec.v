From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2118 Require Export ratio_revision_c_program.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2118.gcd_c_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2118.ratio_revision_lib.
Module Export ProgramPredicates := ratio_revision_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module ratio.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as A), ((_ as B), ((_ as L), ((_ as out_num), (_ as out_den))))) =>
  (“ (1 <= A) ”
  &&  “ (A <= 1000000) ”
  &&  “ (1 <= B) ”
  &&  “ (B <= 1000000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= 100) ”
  &&  “ (A <= (L * B )) ”
  &&  ((out_num) # Int  |->_)
  **  ((out_den) # Int  |->_)))
  (fun '((_ as A), ((_ as B), ((_ as L), ((_ as out_num), (_ as out_den))))) (_ : unit) =>
  (EX (u: Z)  (v: Z) ,
  “ (RatioSpec A B L u v ) ”
  &&  ((out_num) # Int  |-> u)
  **  ((out_den) # Int  |-> v)))
  F.
End WithCEnv.
End ratio.
Module gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype := SimpleC.EE.LLM_bench.NOIP.y2014.P2118.gcd_c_program_spec.Specs.gcd.default.
End WithCEnv.
End gcd.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype := SimpleC.EE.LLM_bench.NOIP.y2014.P2118.gcd_c_program_spec.Specs.abs.default.
End WithCEnv.
End abs.
End Specs.

Module FnPtrSpec.
Module ratio.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "ratio" ) ) Specs.ratio.default.
End WithCEnv.
End ratio.
Module gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.NOIP.y2014.P2118.gcd_c_program_spec.FnPtrSpec.gcd.default.
End WithCEnv.
End gcd.
Module abs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion := SimpleC.EE.LLM_bench.NOIP.y2014.P2118.gcd_c_program_spec.FnPtrSpec.abs.default.
End WithCEnv.
End abs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
