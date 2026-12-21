From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P044_545C_woodcutters_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.
Module Export ProgramPredicates := P044_545C_woodcutters_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i64; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (trees: (@list (Z * Z))),
ALL (positions: (@list Z)),
ALL (heights: (@list Z)),
HoareFun ([ * i64;  * i64; i32], i32)%ctype
  (fun '((_ as x), ((_ as h), (_ as n))) =>
  (“ (1 <= ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (((@Zlength (Z * Z)) (trees)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (Z * Z)) (trees)))) -> (((1 <= ((@fst Z Z) ((Znth i trees inhabitant)))) /\ (((@fst Z Z) ((Znth i trees inhabitant))) <= 1000000000)) /\ ((1 <= ((@snd Z Z) ((Znth i trees inhabitant)))) /\ (((@snd Z Z) ((Znth i trees inhabitant))) <= 1000000000)))) ”
  &&  “ (Pre trees ) ”
  &&  “ (n = ((@Zlength (Z * Z)) (trees))) ”
  &&  “ (((@Zlength Z) (positions)) = n) ”
  &&  “ (((@Zlength Z) (heights)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((@fst Z Z) ((Znth i trees inhabitant))) = (Znth i positions 0)) /\ (((@snd Z Z) ((Znth i trees inhabitant))) = (Znth i heights 0)))) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )))
  (fun '((_ as x), ((_ as h), (_ as n))) retval =>
  (“ (Spec trees retval ) ”
  &&  (Int64Array.full x n positions )
  **  (Int64Array.full h n heights )))
  F.
End WithCEnv.
End solver.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
