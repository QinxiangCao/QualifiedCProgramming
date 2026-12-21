From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum Require Export split_array_largest_sum_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_lib.
Module Export ProgramPredicates := split_array_largest_sum_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module splitArrayLargestSum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as arr), ((_ as n), (_ as m))) =>
  (EX (ans: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  “ ((sum (l)) <= 1000000000) ”
  &&  “ (MinimizedMaxSegmentSum l m ans ) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= 1000000000) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), (_ as m))) retval =>
  (“ (MinimizedMaxSegmentSum l m retval ) ”
  &&  (IntArray.full arr n l )))
  F.
End WithCEnv.
End splitArrayLargestSum.
Module check.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as m), (_ as cap)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= n) ”
  &&  “ (0 <= cap) ”
  &&  “ (cap <= 1000000000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (0)) l ) ”
  &&  “ ((@Forall Z) (Z.gt (100000000)) l ) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as m), (_ as cap)))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> (SplitFeasible l m cap )) ”
  &&  “ ((retval = 0) -> (SplitInfeasible l m cap )) ”
  &&  (IntArray.full arr n l )))
  F.
End WithCEnv.
End check.
End Specs.

Module FnPtrSpec.
Module splitArrayLargestSum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "splitArrayLargestSum" ) ) Specs.splitArrayLargestSum.default.
End WithCEnv.
End splitArrayLargestSum.
Module check.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "check" ) ) Specs.check.default.
End WithCEnv.
End check.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
