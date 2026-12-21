From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export strstr_tw_bridge_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.strstr_tw_bridge_lib.
Module Export ProgramPredicates := strstr_tw_bridge_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module strstr_tw_bridge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64;  * u8; i32],  * void)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (ho: Z),
ALL (hl: Z),
ALL (no: Z),
HoareFun ([ * u8; u64;  * u8; i32],  * void)%ctype
  (fun '((_ as hs), ((_ as known), ((_ as ne), (_ as nl)))) =>
  (“ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  “ (256 < nl) ”
  &&  “ (nl <= known) ”
  &&  “ (known <= hl) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as hs), ((_ as known), ((_ as ne), (_ as nl)))) retval =>
  (“ (hp_result bytes base ho hl no nl retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End strstr_tw_bridge.
Module two_way_long_needle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64;  * u8; i32],  * void)%ctype :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
HoareFun ([ * u8; u64;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (tw_nonzero_bytes hay0 ) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= hn) ”
  &&  “ (hn <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack hn hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  (tw_terminator haystack hn )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack hn hay0 )
  **  (UCharArray.full needle needle_len needle0 )
  **  (tw_terminator haystack hn )))
  F.
End WithCEnv.
End two_way_long_needle.
End Specs.

Module FnPtrSpec.
Module strstr_tw_bridge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strstr_tw_bridge" ) ) Specs.strstr_tw_bridge.default.
End WithCEnv.
End strstr_tw_bridge.
Module two_way_long_needle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "two_way_long_needle" ) ) Specs.two_way_long_needle.default.
End WithCEnv.
End two_way_long_needle.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
