From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P039_1955D_inaccurate_subsequence_search_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib.
Module Export ProgramPredicates := P039_1955D_inaccurate_subsequence_search_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
ALL (b_data: (@list Z)),
HoareFun ([ * i32; i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as b), ((_ as m), (_ as k))))) =>
  (“ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (b_data))) ”
  &&  “ (((@Zlength Z) (b_data)) <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (b_data)))) -> ((1 <= (Znth i b_data 0)) /\ ((Znth i b_data 0) <= 1000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (m = ((@Zlength Z) (b_data))) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )))
  (fun '((_ as a), ((_ as n), ((_ as b), ((_ as m), (_ as k))))) retval =>
  (“ (Spec k values b_data retval ) ”
  &&  (IntArray.full a n values )
  **  (IntArray.full b m b_data )
  **  (IntArray.full ( &( "need" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )
  **  (IntArray.full ( &( "have" ) ) 1000001 ((@repeat_Z Z) (0) (1000001)) )))
  F.
End WithCEnv.
End solver.
Module minimum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as a), (_ as b)) =>
  (TT && emp ))
  (fun '((_ as a), (_ as b)) retval =>
  (“ (retval = (z_min (a) (b))) ”
  &&  emp))
  F.
End WithCEnv.
End minimum.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module minimum.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "minimum" ) ) Specs.minimum.default.
End WithCEnv.
End minimum.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
