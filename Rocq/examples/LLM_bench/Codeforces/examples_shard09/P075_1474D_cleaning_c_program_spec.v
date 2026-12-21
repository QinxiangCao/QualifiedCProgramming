From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P075_1474D_cleaning_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P075_1474D_cleaning_lib.
Module Export ProgramPredicates := P075_1474D_cleaning_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32;  * i64;  * i64;  * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32;  * i64;  * i64;  * i8;  * i8], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as pre), ((_ as suf), ((_ as okpre), (_ as oksuf)))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )))
  (fun '((_ as a), ((_ as n), ((_ as pre), ((_ as suf), ((_ as okpre), (_ as oksuf)))))) retval =>
  (“ (Spec values retval ) ”
  &&  (Int64Array.full a (n + 1 ) ((@cons Z) (0) (values)) )
  **  (Int64Array.full_shape pre (n + 1 ) )
  **  (Int64Array.full_shape suf (n + 2 ) )
  **  (CharArray.full_shape okpre (n + 1 ) )
  **  (CharArray.full_shape oksuf (n + 2 ) )))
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
