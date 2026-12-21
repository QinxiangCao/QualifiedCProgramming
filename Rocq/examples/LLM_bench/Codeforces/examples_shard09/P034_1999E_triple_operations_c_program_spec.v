From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P034_1999E_triple_operations_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib.
Module Export ProgramPredicates := P034_1999E_triple_operations_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i32;  * i64], void)%ctype :=
  fun F =>
ALL (ls: (@list Z)),
ALL (rs: (@list Z)),
HoareFun ([i32;  * i32;  * i32;  * i64], void)%ctype
  (fun '((_ as q), ((_ as l), ((_ as r), (_ as out)))) =>
  (“ (1 <= q) ”
  &&  “ (q <= 10000) ”
  &&  “ (((@Zlength Z) (ls)) = q) ”
  &&  “ (((@Zlength Z) (rs)) = q) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < q)) -> (((1 <= (Znth i ls 0)) /\ ((Znth i ls 0) < (Znth i rs 0))) /\ ((Znth i rs 0) <= 200000))) ”
  &&  (IntArray.full l q ls )
  **  (IntArray.full r q rs )
  **  (Int64Array.undef_full out q )
  **  (IntArray.undef_full ( &( "fv" ) ) 200005 )
  **  (Int64Array.undef_full ( &( "pre" ) ) 200005 )))
  (fun '((_ as q), ((_ as l), ((_ as r), (_ as out)))) (_ : unit) =>
  (EX (outs: (@list Z))  (fvs: (@list Z))  (pres: (@list Z)) ,
  “ (((@Zlength Z) (outs)) = q) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < q)) -> (Spec (Znth i ls 0) (Znth i rs 0) (Znth i outs 0) )) ”
  &&  “ (TripleTablesBridge fvs pres ) ”
  &&  (IntArray.full l q ls )
  **  (IntArray.full r q rs )
  **  (Int64Array.full out q outs )
  **  (IntArray.full ( &( "fv" ) ) 200005 fvs )
  **  (Int64Array.full ( &( "pre" ) ) 200005 pres )))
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
