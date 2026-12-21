From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2026.P18115 Require Export chord_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18115.chord_lib.
Module Export ProgramPredicates := chord_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module shortest_chord.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (ChordMinimum a b retval ) ”
  &&  emp))
  F.
End WithCEnv.
End shortest_chord.
Module candidate_lcm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i64)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i64)%ctype
  (fun '((_ as a), ((_ as b), (_ as divisor))) =>
  (“ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  “ (1 <= divisor) ”
  &&  “ (divisor <= 999999999) ”
  &&  emp))
  (fun '((_ as a), ((_ as b), (_ as divisor))) retval =>
  (“ (retval = (aligned_lcm (a) (b) (divisor))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval < 4000000000000000000) ”
  &&  emp))
  F.
End WithCEnv.
End candidate_lcm.
Module gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (“ (0 <= x) ”
  &&  “ (x <= 1999999998) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= 1999999998) ”
  &&  emp))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (retval = (Zgcd (x) (y))) ”
  &&  emp))
  F.
End WithCEnv.
End gcd.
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
Module shortest_chord.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "shortest_chord" ) ) Specs.shortest_chord.default.
End WithCEnv.
End shortest_chord.
Module candidate_lcm.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "candidate_lcm" ) ) Specs.candidate_lcm.default.
End WithCEnv.
End candidate_lcm.
Module gcd.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcd" ) ) Specs.gcd.default.
End WithCEnv.
End gcd.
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
End NamedFunctionSpecs.
