From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7114 Require Export stringmatch_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7114.stringmatch_lib.
Module Export ProgramPredicates := stringmatch_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module count_decompositions.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i32;  * i32], i64)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i8; i32;  * i32;  * i32], i64)%ctype
  (fun '((_ as s), ((_ as n), ((_ as z), (_ as suffix_odd)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  (CharArray.full s n l )
  **  (IntArray.undef_full z n )
  **  (IntArray.undef_full suffix_odd (n + 1 ) )))
  (fun '((_ as s), ((_ as n), ((_ as z), (_ as suffix_odd)))) retval =>
  (EX (zz: (@list Z))  (ss: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (((@Zlength Z) (ss)) = (n + 1 )) ”
  &&  “ (StringMatchingSpec l retval ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz )
  **  (IntArray.full suffix_odd (n + 1 ) ss )))
  F.
End WithCEnv.
End count_decompositions.
Module build_z.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i8; i32;  * i32], void)%ctype
  (fun '((_ as s), ((_ as n), (_ as z))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1048576) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((97 <= (Znth t l 0)) /\ ((Znth t l 0) <= 122))) ”
  &&  (CharArray.full s n l )
  **  (IntArray.undef_full z n )))
  (fun '((_ as s), ((_ as n), (_ as z))) (_ : unit) =>
  (EX (zz: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (zz)) = n) ”
  &&  “ (ZPrefixTable l zz n ) ”
  &&  (CharArray.full s n l )
  **  (IntArray.full z n zz )))
  F.
End WithCEnv.
End build_z.
End Specs.

Module FnPtrSpec.
Module count_decompositions.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_decompositions" ) ) Specs.count_decompositions.default.
End WithCEnv.
End count_decompositions.
Module build_z.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_z" ) ) Specs.build_z.default.
End WithCEnv.
End build_z.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
