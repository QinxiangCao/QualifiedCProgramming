From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P035_807B_t_shirt_hunt_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P035_807B_t_shirt_hunt_lib.
Module Export ProgramPredicates := P035_807B_t_shirt_hunt_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as p), ((_ as x), (_ as y))) =>
  (“ (26 <= p) ”
  &&  “ (p <= 500) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= x) ”
  &&  “ (x <= 20000) ”
  &&  “ (Pre p x y ) ”
  &&  emp))
  (fun '((_ as p), ((_ as x), (_ as y))) retval =>
  (“ (Spec p x y retval ) ”
  &&  emp))
  F.
End WithCEnv.
End solver.
Module wins.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as place), (_ as score)) =>
  (“ (26 <= place) ”
  &&  “ (place <= 500) ”
  &&  “ (0 <= score) ”
  &&  “ (score <= INT_MAX) ”
  &&  emp))
  (fun '((_ as place), (_ as score)) retval =>
(orp
  (“ (retval = 1) ”
  &&  “ (ShirtSelection score place ) ”
  &&  emp)
  (“ (retval = 0) ”
  &&  “ (NoShirtSelection score place ) ”
  &&  emp)))
  F.
End WithCEnv.
End wins.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module wins.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "wins" ) ) Specs.wins.default.
End WithCEnv.
End wins.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
