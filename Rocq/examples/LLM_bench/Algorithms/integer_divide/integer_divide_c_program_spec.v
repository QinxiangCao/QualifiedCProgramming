From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.integer_divide Require Export integer_divide_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.integer_divide.integer_divide_lib.
Module Export ProgramPredicates := integer_divide_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module divide.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32], void)%ctype :=
  fun F =>
ALL (original: Z),
HoareFun ([i32;  * i32], void)%ctype
  (fun '((_ as n), (_ as p)) =>
  (“ (n = original) ”
  &&  “ (1 <= original) ”
  &&  “ (original <= INT_MAX) ”
  &&  (IntArray.undef_full p original )))
  (fun '((_ as n), (_ as p)) (_ : unit) =>
  (EX (factors: (@list Z)) ,
  “ (PrimeFactorization original factors ) ”
  &&  (IntArray.undef_seg p 0 1 )
  **  (IntArray.seg p 1 (1 + ((@Zlength Z) (factors)) ) factors )
  **  (IntArray.undef_seg p (1 + ((@Zlength Z) (factors)) ) original )))
  F.
End WithCEnv.
End divide.
End Specs.

Module FnPtrSpec.
Module divide.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "divide" ) ) Specs.divide.default.
End WithCEnv.
End divide.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
