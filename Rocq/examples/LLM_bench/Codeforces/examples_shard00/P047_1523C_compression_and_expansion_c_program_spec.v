From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Export P047_1523C_compression_and_expansion_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P047_1523C_compression_and_expansion_lib.
Module Export ProgramPredicates := P047_1523C_compression_and_expansion_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (last_numbers: (@list Z)),
HoareFun ([ * i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as values), ((_ as n), ((_ as flat), (_ as lengths)))) =>
  (“ (1 <= ((@Zlength Z) (last_numbers))) ”
  &&  “ (((@Zlength Z) (last_numbers)) <= 1000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (last_numbers)))) -> ((1 <= (Znth i last_numbers 0)) /\ ((Znth i last_numbers 0) <= ((@Zlength Z) (last_numbers))))) ”
  &&  “ (Pre last_numbers ) ”
  &&  “ (n = ((@Zlength Z) (last_numbers))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.undef_full flat (n * n ) )
  **  (IntArray.undef_full lengths n )))
  (fun '((_ as values), ((_ as n), ((_ as flat), (_ as lengths)))) retval =>
  (EX (result: (@list (@list Z)))  (lengths_data: (@list Z)) ,
  “ (Spec last_numbers result ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((Znth i lengths_data 0) = ((@Zlength Z) ((Znth i result inhabitant))))) ”
  &&  “ (retval = ((@Zlength Z) ((concat (result))))) ”
  &&  (IntArray.full values n last_numbers )
  **  (IntArray.full flat ((@Zlength Z) ((concat (result)))) (concat (result)) )
  **  (IntArray.undef_seg flat ((@Zlength Z) ((concat (result)))) (n * n ) )
  **  (IntArray.full lengths n lengths_data )))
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
