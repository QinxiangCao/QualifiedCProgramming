From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication Require Export matrix_chain_multiplication_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_lib.
Module Export ProgramPredicates := matrix_chain_multiplication_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module matrixChainMinCost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (dimensions_l: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as dimensions), (_ as matrix_count)) =>
  (“ (1 <= matrix_count) ”
  &&  “ (matrix_count <= 8) ”
  &&  “ (((@Zlength Z) (dimensions_l)) = (matrix_count + 1 )) ”
  &&  “ (((@Zlength Z) (dimensions_l)) = (matrix_count + 1 )) ”
  &&  “ ((@Forall Z) (Z.le (1)) dimensions_l ) ”
  &&  “ ((@Forall Z) (Z.ge (100)) dimensions_l ) ”
  &&  (IntArray.full dimensions (matrix_count + 1 ) dimensions_l )))
  (fun '((_ as dimensions), (_ as matrix_count)) retval =>
  (“ (MatrixChainOptimalCost dimensions_l matrix_count retval ) ”
  &&  (IntArray.full dimensions (matrix_count + 1 ) dimensions_l )))
  F.
End WithCEnv.
End matrixChainMinCost.
End Specs.

Module FnPtrSpec.
Module matrixChainMinCost.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "matrixChainMinCost" ) ) Specs.matrixChainMinCost.default.
End WithCEnv.
End matrixChainMinCost.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
