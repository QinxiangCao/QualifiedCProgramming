From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1090 Require Export P1090_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1090.P1090_lib.
Module Export ProgramPredicates := P1090_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module merge_fruits.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as weights), (_ as n)) =>
  (EX (best: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 10000) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (20000)) input ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= INT_MAX) ”
  &&  “ (HuffmanOptimalCost input best ) ”
  &&  (IntArray.full weights n input )))
  (fun '((_ as weights), (_ as n)) retval =>
  (“ (HuffmanOptimalCost input retval ) ”
  &&  (IntArray.full weights n input )))
  F.
End WithCEnv.
End merge_fruits.
Module heap_pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (before: (@list Z)),
ALL (end_: Z),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as heap), (_ as size)) =>
  (“ (1 <= size) ”
  &&  “ (size <= 10000) ”
  &&  “ (end_ = (size + 1 )) ”
  &&  “ (FruitHeap before ) ”
  &&  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )))
  (fun '((_ as heap), (_ as size)) retval =>
  (EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ (FruitHeapRemove before after retval ) ”
  &&  (IntArray.seg heap 1 size after )
  **  (IntArray.undef_seg heap size 10001 )))
  F.
End WithCEnv.
End heap_pop.
Module heap_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (before: (@list Z)),
ALL (end_: Z),
HoareFun ([ * i32; i32; i32], void)%ctype
  (fun '((_ as heap), ((_ as size), (_ as weight))) =>
  (“ (0 <= size) ”
  &&  “ (size < 10000) ”
  &&  “ (end_ = (size + 1 )) ”
  &&  “ (FruitHeap before ) ”
  &&  (IntArray.seg heap 1 end_ before )
  **  (IntArray.undef_seg heap end_ 10001 )))
  (fun '((_ as heap), ((_ as size), (_ as weight))) (_ : unit) =>
  (EX (after: (@list Z)) ,
  “ (FruitHeap after ) ”
  &&  “ ((@Permutation Z) ((@cons Z) (weight) (before)) after ) ”
  &&  (IntArray.seg heap 1 (size + 2 ) after )
  **  (IntArray.undef_seg heap (size + 2 ) 10001 )))
  F.
End WithCEnv.
End heap_push.
End Specs.

Module FnPtrSpec.
Module merge_fruits.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "merge_fruits" ) ) Specs.merge_fruits.default.
End WithCEnv.
End merge_fruits.
Module heap_pop.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "heap_pop" ) ) Specs.heap_pop.default.
End WithCEnv.
End heap_pop.
Module heap_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "heap_push" ) ) Specs.heap_push.default.
End WithCEnv.
End heap_push.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
