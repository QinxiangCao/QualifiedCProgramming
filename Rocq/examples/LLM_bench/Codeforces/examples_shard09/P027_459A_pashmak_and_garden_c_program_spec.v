From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P027_459A_pashmak_and_garden_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P027_459A_pashmak_and_garden_lib.
Module Export ProgramPredicates := P027_459A_pashmak_and_garden_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), (_ as out))))) =>
  (“ ((-100) <= x1) ”
  &&  “ (x1 <= 100) ”
  &&  “ ((-100) <= y1) ”
  &&  “ (y1 <= 100) ”
  &&  “ ((-100) <= x2) ”
  &&  “ (x2 <= 100) ”
  &&  “ ((-100) <= y2) ”
  &&  “ (y2 <= 100) ”
  &&  “ (Pre x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 )))
  (fun '((_ as x1), ((_ as y1), ((_ as x2), ((_ as y2), (_ as out))))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (NoCompletion x1 y1 x2 y2 ) ”
  &&  (IntArray.undef_full out 4 ))
  (EX (x3: Z)  (y3: Z)  (x4: Z)  (y4: Z) ,
  “ (retval = 1) ”
  &&  “ (CompletesSquare x1 y1 x2 y2 x3 y3 x4 y4 ) ”
  &&  (IntArray.full out 4 ((@cons Z) (x3) (((@cons Z) (y3) (((@cons Z) (x4) (((@cons Z) (y4) ((@nil Z))))))))) ))))
  F.
End WithCEnv.
End solver.
Module iabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun x =>
  (“ ((-200) <= x) ”
  &&  “ (x <= 200) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Z.abs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End iabs.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module iabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "iabs" ) ) Specs.iabs.default.
End WithCEnv.
End iabs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
