From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.huffman_encoding Require Export huffman_encoding_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.huffman_encoding.huffman_encoding_lib.
Module Export ProgramPredicates := huffman_encoding_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module huffman_cost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (weights_l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as weights), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 8) ”
  &&  “ (((@Zlength Z) (weights_l)) = n) ”
  &&  “ ((@Forall Z) (Z.le (1)) weights_l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) weights_l ) ”
  &&  (IntArray.full weights n weights_l )))
  (fun '((_ as weights), (_ as n)) retval =>
  (“ (HuffmanOptimalCost weights_l retval ) ”
  &&  (IntArray.full weights n weights_l )))
  F.
End WithCEnv.
End huffman_cost.
End Specs.

Module FnPtrSpec.
Module huffman_cost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "huffman_cost" ) ) Specs.huffman_cost.default.
End WithCEnv.
End huffman_cost.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
