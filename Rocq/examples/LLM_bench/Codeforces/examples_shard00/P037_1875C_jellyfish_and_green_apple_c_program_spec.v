From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P037_1875C_jellyfish_and_green_apple_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib.
Module Export ProgramPredicates := P037_1875C_jellyfish_and_green_apple_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  emp))
  (fun '((_ as n), (_ as m)) retval =>
  (“ (Spec n m retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module gcdll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 1000000000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (GcdValue (a) (b))) ”
  &&  emp))
  F.
End WithCEnv.
End gcdll.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module gcdll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcdll" ) ) Specs.gcdll.default.
End WithCEnv.
End gcdll.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
