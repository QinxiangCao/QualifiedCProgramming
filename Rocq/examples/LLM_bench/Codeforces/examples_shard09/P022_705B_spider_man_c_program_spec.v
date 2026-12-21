From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P022_705B_spider_man_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P022_705B_spider_man_lib.
Module Export ProgramPredicates := P022_705B_spider_man_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64; i32;  * i32], void)%ctype :=
  fun F =>
ALL (added_values: (@list Z)),
HoareFun ([ * i64; i32;  * i32], void)%ctype
  (fun '((_ as added), ((_ as n), (_ as out))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i added_values 0)) /\ ((Znth i added_values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (added_values))) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full_shape out n )))
  (fun '((_ as added), ((_ as n), (_ as out))) (_ : unit) =>
  (EX (result: (@list Z)) ,
  “ (Spec added_values result ) ”
  &&  (Int64Array.full added n added_values )
  **  (IntArray.full out n result )))
  F.
End WithCEnv.
End solver.
Module next_parity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i64], i32)%ctype :=
  fun F =>
HoareFun ([i32; i64], i32)%ctype
  (fun '((_ as par), (_ as a)) =>
  (“ (0 <= par) ”
  &&  “ (par <= 1) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 1000000000) ”
  &&  emp))
  (fun '((_ as par), (_ as a)) retval =>
  (“ (NextParity par a retval ) ”
  &&  emp))
  F.
End WithCEnv.
End next_parity.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module next_parity.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "next_parity" ) ) Specs.next_parity.default.
End WithCEnv.
End next_parity.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
