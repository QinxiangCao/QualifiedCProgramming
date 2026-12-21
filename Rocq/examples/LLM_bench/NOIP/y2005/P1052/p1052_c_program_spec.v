From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1052 Require Export p1052_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1052.p1052_lib.
Module Export ProgramPredicates := p1052_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module min_stone_landings.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (locations: (@list Z)),
HoareFun ([i32; i32; i32; i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as length), ((_ as min_jump), ((_ as max_jump), ((_ as stone_count), ((_ as stones), (_ as cost)))))) =>
  (“ (1 <= length) ”
  &&  “ (length <= 1000000000) ”
  &&  “ (1 <= min_jump) ”
  &&  “ (min_jump <= max_jump) ”
  &&  “ (max_jump <= 10) ”
  &&  “ (1 <= stone_count) ”
  &&  “ (stone_count <= 100) ”
  &&  “ (mono_inc locations ) ”
  &&  “ ((@Forall Z) (Z.le (1)) locations ) ”
  &&  “ ((@Forall Z) (Z.ge ((length - 1 ))) locations ) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.undef_seg cost 0 9302 )))
  (fun '((_ as length), ((_ as min_jump), ((_ as max_jump), ((_ as stone_count), ((_ as stones), (_ as cost)))))) retval =>
  (EX (written: Z)  (table: (@list Z)) ,
  “ (MinimumStoneLandings locations length min_jump max_jump retval ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 9302) ”
  &&  (IntArray.full stones stone_count locations )
  **  (IntArray.seg cost 0 written table )
  **  (IntArray.undef_seg cost written 9302 )))
  F.
End WithCEnv.
End min_stone_landings.
End Specs.

Module FnPtrSpec.
Module min_stone_landings.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "min_stone_landings" ) ) Specs.min_stone_landings.default.
End WithCEnv.
End min_stone_landings.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
