From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P008_1537B_bad_boy_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_lib.
Module Export ProgramPredicates := P008_1537B_bad_boy_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64; i64; i64;  * i64], void)%ctype :=
  fun F =>
ALL (start: (Z * Z)),
HoareFun ([i64; i64; i64; i64;  * i64], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as i), ((_ as j), (_ as out))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000000000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000000000) ”
  &&  “ (i = (zpair_fst (start))) ”
  &&  “ (j = (zpair_snd (start))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= j) ”
  &&  “ (j <= m) ”
  &&  (Int64Array.undef_full out 4 )))
  (fun '((_ as n), ((_ as m), ((_ as i), ((_ as j), (_ as out))))) (_ : unit) =>
  (EX (p: (Z * Z))  (q: (Z * Z)) ,
  “ (Spec n m start p q ) ”
  &&  (Int64Array.full out 4 ((@cons Z) ((zpair_fst (p))) (((@cons Z) ((zpair_snd (p))) (((@cons Z) ((zpair_fst (q))) (((@cons Z) ((zpair_snd (q))) ((@nil Z))))))))) )))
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
