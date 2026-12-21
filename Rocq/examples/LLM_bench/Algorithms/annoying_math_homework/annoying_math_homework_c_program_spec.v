From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework Require Export annoying_math_homework_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.annoying_math_homework.annoying_math_homework_lib.
Module Export ProgramPredicates := annoying_math_homework_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module interval_digits_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i32)%ctype :=
  fun F =>
HoareFun ([i64; i64], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (1 <= x) ”
  &&  “ (x <= y) ”
  &&  “ (y <= 1000000000000000000) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (IntervalDigitSum x y retval ) ”
  &&  emp))
  F.
End WithCEnv.
End interval_digits_sum.
Module prefix_digits_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (dp_l: (@list Z)),
HoareFun ([i64;  * i32;  * i32], i32)%ctype
  (fun '((_ as x), ((_ as dp), (_ as digits))) =>
  (“ (0 <= x) ”
  &&  “ (x <= 1000000000000000000) ”
  &&  “ (DigitDPTable dp_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )))
  (fun '((_ as x), ((_ as dp), (_ as digits))) retval =>
  (“ (PrefixDigitSum x retval ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.undef_full digits 20 )))
  F.
End WithCEnv.
End prefix_digits_sum.
Module digits_sum_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32], void)%ctype :=
  fun F =>
HoareFun ([ * i32;  * i32], void)%ctype
  (fun '((_ as dp), (_ as power)) =>
  ((IntArray.undef_full dp 200 )
  **  (IntArray.undef_full power 20 )))
  (fun '((_ as dp), (_ as power)) (_ : unit) =>
  (EX (dp_l: (@list Z))  (power_l: (@list Z)) ,
  “ (DigitDPTable dp_l ) ”
  &&  “ (PowerTable power_l ) ”
  &&  (IntArray.full dp 200 dp_l )
  **  (IntArray.full power 20 power_l )))
  F.
End WithCEnv.
End digits_sum_init.
End Specs.

Module FnPtrSpec.
Module interval_digits_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "interval_digits_sum" ) ) Specs.interval_digits_sum.default.
End WithCEnv.
End interval_digits_sum.
Module prefix_digits_sum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "prefix_digits_sum" ) ) Specs.prefix_digits_sum.default.
End WithCEnv.
End prefix_digits_sum.
Module digits_sum_init.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "digits_sum_init" ) ) Specs.digits_sum_init.default.
End WithCEnv.
End digits_sum_init.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
