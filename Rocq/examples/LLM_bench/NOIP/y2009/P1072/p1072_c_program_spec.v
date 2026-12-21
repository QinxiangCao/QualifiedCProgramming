From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1072 Require Export p1072_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1072.p1072_lib.
Module Export ProgramPredicates := p1072_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_hankson_solutions.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32], i32)%ctype
  (fun '((_ as a0), ((_ as a1), ((_ as b0), (_ as b1)))) =>
  (“ (p1072_pre a0 a1 b0 b1 ) ”
  &&  emp))
  (fun '((_ as a0), ((_ as a1), ((_ as b0), (_ as b1)))) retval =>
  (“ (p1072_spec a0 a1 b0 b1 retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= b1) ”
  &&  emp))
  F.
End WithCEnv.
End count_hankson_solutions.
Module is_hankson_solution.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as candidate), ((_ as a0), ((_ as a1), ((_ as b0), (_ as b1))))) =>
  (“ (p1072_pre a0 a1 b0 b1 ) ”
  &&  “ (1 <= candidate) ”
  &&  “ (candidate <= b1) ”
  &&  “ ((b1 % ( candidate ) ) = 0) ”
  &&  emp))
  (fun '((_ as candidate), ((_ as a0), ((_ as a1), ((_ as b0), (_ as b1))))) retval =>
  (“ (retval = (hankson_solution_indicator (a0) (a1) (b0) (b1) (candidate))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  emp))
  F.
End WithCEnv.
End is_hankson_solution.
Module positive_gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as left), (_ as right)) =>
  (“ (1 <= left) ”
  &&  “ (left <= 2000000000) ”
  &&  “ (1 <= right) ”
  &&  “ (right <= 2000000000) ”
  &&  emp))
  (fun '((_ as left), (_ as right)) retval =>
  (“ (1 <= retval) ”
  &&  “ (retval <= 2000000000) ”
  &&  “ (retval = (Z.gcd (left) (right))) ”
  &&  emp))
  F.
End WithCEnv.
End positive_gcd.
End Specs.

Module FnPtrSpec.
Module count_hankson_solutions.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_hankson_solutions" ) ) Specs.count_hankson_solutions.default.
End WithCEnv.
End count_hankson_solutions.
Module is_hankson_solution.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "is_hankson_solution" ) ) Specs.is_hankson_solution.default.
End WithCEnv.
End is_hankson_solution.
Module positive_gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "positive_gcd" ) ) Specs.positive_gcd.default.
End WithCEnv.
End positive_gcd.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
