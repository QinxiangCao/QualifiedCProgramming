From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P014_1784A_monsters_easy_version_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_lib.
Module Export ProgramPredicates := P014_1784A_monsters_easy_version_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i64)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i64)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input))))) ”
  &&  (IntArray.full a n input )))
  (fun '((_ as a), (_ as n)) retval =>
  (EX (post: (@list Z)) ,
  “ (Spec input retval ) ”
  &&  (IntArray.full a n post )))
  F.
End WithCEnv.
End solver.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  (IntArray.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  “ (FullPreparationSpecBridge contents sorted ) ”
  &&  (IntArray.full base nmemb sorted )))
  F.
End WithCEnv.
End qsort.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End WithCEnv.
End qsort.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
