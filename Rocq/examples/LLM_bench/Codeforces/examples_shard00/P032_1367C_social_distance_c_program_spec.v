From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P032_1367C_social_distance_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P032_1367C_social_distance_lib.
Module Export ProgramPredicates := P032_1367C_social_distance_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32], i32)%ctype :=
  fun F =>
ALL (seats: (@list Z)),
HoareFun ([ * i8; i32; i32], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as k))) =>
  (“ (n = ((@Zlength Z) (seats))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (seats))) ”
  &&  “ (((@Zlength Z) (seats)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (seats)))) -> (((Znth i seats 0) = 48) \/ ((Znth i seats 0) = 49))) ”
  &&  “ (Pre k seats ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), ((_ as n), (_ as k))) retval =>
  (“ (Spec k seats retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (seats) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
End WithCEnv.
End malloc.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End WithCEnv.
End free.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End WithCEnv.
End malloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
