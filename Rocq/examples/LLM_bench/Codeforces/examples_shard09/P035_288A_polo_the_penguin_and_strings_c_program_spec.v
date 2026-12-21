From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P035_288A_polo_the_penguin_and_strings_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P035_288A_polo_the_penguin_and_strings_lib.
Module Export ProgramPredicates := P035_288A_polo_the_penguin_and_strings_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i8], i32)%ctype :=
  fun F =>
ALL (length: Z),
ALL (alphabet_size: Z),
HoareFun ([i32; i32;  * i8], i32)%ctype
  (fun '((_ as n), ((_ as k), (_ as out))) =>
  (“ (1 <= length) ”
  &&  “ (length <= 1000000) ”
  &&  “ (1 <= alphabet_size) ”
  &&  “ (alphabet_size <= 26) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  (CharArray.undef_full out (n + 1 ) )))
  (fun '((_ as n), ((_ as k), (_ as out))) retval =>
(orp
  (EX (out_spec: (@option (@list Z)))  (xs: (@list Z)) ,
  “ (Spec length alphabet_size out_spec ) ”
  &&  “ (P035ReturnBridge out_spec retval ) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (out_spec = ((@Some (@list Z)) (xs))) ”
  &&  “ (retval = 1) ”
  &&  “ (((@Zlength Z) (xs)) = n) ”
  &&  (CharArray.full out (n + 1 ) ((@app Z) (xs) (((@cons Z) (0) ((@nil Z))))) ))
  (EX (out_spec_2: (@option (@list Z))) ,
  “ (Spec length alphabet_size out_spec_2 ) ”
  &&  “ (P035ReturnBridge out_spec_2 retval ) ”
  &&  “ (n = length) ”
  &&  “ (k = alphabet_size) ”
  &&  “ (out_spec_2 = (@None (@list Z))) ”
  &&  “ (retval = 0) ”
  &&  (CharArray.undef_full out (n + 1 ) ))))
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
