From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P047_1582D_vupsen_pupsen_and_0_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P047_1582D_vupsen_pupsen_and_0_lib.
Module Export ProgramPredicates := P047_1582D_vupsen_pupsen_and_0_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i64], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32;  * i64], void)%ctype
  (fun '((_ as a), ((_ as n), (_ as b))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((-10000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 10000)) /\ ((Znth i values 0) <> 0))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.undef_full b n )))
  (fun '((_ as a), ((_ as n), (_ as b))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec values out ) ”
  &&  (IntArray.full a n values )
  **  (Int64Array.full b n out )))
  F.
End WithCEnv.
End solver.
Module pair_fill.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64;  * i64], void)%ctype :=
  fun F =>
HoareFun ([i64; i64;  * i64], void)%ctype
  (fun '((_ as a), ((_ as b), (_ as out))) =>
  (“ ((-10000) <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (a <> 0) ”
  &&  “ ((-10000) <= b) ”
  &&  “ (b <= 10000) ”
  &&  “ (b <> 0) ”
  &&  (Int64Array.undef_full out 2 )))
  (fun '((_ as a), ((_ as b), (_ as out))) (_ : unit) =>
  (EX (pair_out: (@list Z)) ,
  “ (OutputPrefix ((@cons Z) (a) (((@cons Z) (b) ((@nil Z))))) pair_out 0 ) ”
  &&  (Int64Array.full out 2 pair_out )))
  F.
End WithCEnv.
End pair_fill.
Module gcdll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64; i64], i64)%ctype :=
  fun F =>
HoareFun ([i64; i64], i64)%ctype
  (fun '((_ as a), (_ as b)) =>
  (“ (1 <= a) ”
  &&  “ (a <= 10000) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 10000) ”
  &&  emp))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (GcdValue (a) (b))) ”
  &&  emp))
  F.
End WithCEnv.
End gcdll.
Module llabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i64], i64)%ctype :=
  fun F =>
HoareFun ([i64], i64)%ctype
  (fun x =>
  (“ ((-10000) <= x) ”
  &&  “ (x <= 10000) ”
  &&  emp))
  (fun x retval =>
  (“ (retval = (Z.abs (x))) ”
  &&  emp))
  F.
End WithCEnv.
End llabs.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module pair_fill.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "pair_fill" ) ) Specs.pair_fill.default.
End WithCEnv.
End pair_fill.
Module gcdll.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gcdll" ) ) Specs.gcdll.default.
End WithCEnv.
End gcdll.
Module llabs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "llabs" ) ) Specs.llabs.default.
End WithCEnv.
End llabs.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
