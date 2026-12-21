From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P061_2042C_competitive_fishing_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.
Module Export ProgramPredicates := P061_2042C_competitive_fishing_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i64], i32)%ctype :=
  fun F =>
ALL (f: (@list Z)),
HoareFun ([ * i8; i32; i64], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as k))) =>
  (“ (2 <= ((@Zlength Z) (f))) ”
  &&  “ (((@Zlength Z) (f)) <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (f)))) -> (((Znth i f 0) = 48) \/ ((Znth i f 0) = 49))) ”
  &&  “ (n = ((@Zlength Z) (f))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), ((_ as n), (_ as k))) retval =>
  (“ (Spec k f retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (f) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End solver.
Module free.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  ((IntArray.full ptr ((@Zlength Z) (values)) values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free.
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT)) ”
  &&  (IntArray.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (decreasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (IntArray.full base nmemb sorted )))
  F.
End WithCEnv.
End qsort.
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
Module cmp_desc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (va: Z),
ALL (vb: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)))
  (fun '((_ as x), (_ as y)) retval =>
(orp
  (“ (vb = va) ”
  &&  “ (retval = 0) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb))
(orp
  (“ (vb < va) ”
  &&  “ (retval = (-1)) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb))
  (“ (vb > va) ”
  &&  “ (retval = 1) ”
  &&  ((x) # Int  |-> va)
  **  ((y) # Int  |-> vb)))))
  F.
End WithCEnv.
End cmp_desc.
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
Module qsort.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End WithCEnv.
End qsort.
Module malloc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End WithCEnv.
End malloc.
Module cmp_desc.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_desc" ) ) Specs.cmp_desc.default.
End WithCEnv.
End cmp_desc.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
