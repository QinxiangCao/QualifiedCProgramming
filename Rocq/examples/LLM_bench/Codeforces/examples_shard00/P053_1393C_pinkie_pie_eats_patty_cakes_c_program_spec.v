From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P053_1393C_pinkie_pie_eats_patty_cakes_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P053_1393C_pinkie_pie_eats_patty_cakes_lib.
Module Export ProgramPredicates := P053_1393C_pinkie_pie_eats_patty_cakes_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (2 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= ((@Zlength Z) (values))))) ”
  &&  “ (Pre values ) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )))
  (fun '((_ as a), (_ as n)) retval =>
  (“ (Spec values retval ) ”
  &&  (IntArray.full a n values )))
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
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End WithCEnv.
End calloc.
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
Module calloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition calloc_int : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int.
End WithCEnv.
End calloc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
