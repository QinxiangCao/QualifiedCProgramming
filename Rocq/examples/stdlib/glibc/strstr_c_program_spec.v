From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export strstr_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.strstr_lib.
Module Export ProgramPredicates := strstr_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8],  * i8)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (ho: Z),
ALL (hl: Z),
ALL (no: Z),
ALL (nl: Z),
HoareFun ([ * i8;  * i8],  * i8)%ctype
  (fun '((_ as haystack), (_ as needle)) =>
  (“ (haystack = (base + ho )) ”
  &&  “ (needle = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no nl ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as haystack), (_ as needle)) retval =>
  (“ (hp_result bytes base ho hl no nl retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End strstr.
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
Module horspool_memmem_refinement.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void; u64;  * void; u64],  * void)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (hayoff: Z),
ALL (needleoff: Z),
ALL (haylen: Z),
HoareFun ([ * void; u64;  * void; u64],  * void)%ctype
  (fun '((_ as haystack), ((_ as hs_len), ((_ as needle), (_ as ne_len)))) =>
  (“ (haystack = (base + (hayoff * sizeof(UCHAR) ) )) ”
  &&  “ (needle = (base + (needleoff * sizeof(UCHAR) ) )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= needleoff) ”
  &&  “ (ne_len <= hs_len) ”
  &&  “ (hs_len <= haylen) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  “ (3 <= ne_len) ”
  &&  “ (ne_len <= 256) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ ((needleoff + ne_len ) <= length) ”
  &&  “ (length <= INT_MAX) ”
  &&  “ (hp_inputs bytes length hayoff haylen needleoff ne_len ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as haystack), ((_ as hs_len), ((_ as needle), (_ as ne_len)))) retval =>
  (“ (hp_result bytes base hayoff haylen needleoff ne_len retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End horspool_memmem_refinement.
Module strstr3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8;  * u8],  * i8)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (ho: Z),
ALL (hl: Z),
ALL (no: Z),
HoareFun ([ * u8;  * u8],  * i8)%ctype
  (fun '((_ as hs), (_ as ne)) =>
  (“ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 3 ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as hs), (_ as ne)) retval =>
  (“ (hp_result bytes base ho hl no 3 retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End strstr3.
Module strstr2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8;  * u8],  * i8)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (ho: Z),
ALL (hl: Z),
ALL (no: Z),
HoareFun ([ * u8;  * u8],  * i8)%ctype
  (fun '((_ as hs), (_ as ne)) =>
  (“ (hs = (base + ho )) ”
  &&  “ (ne = (base + no )) ”
  &&  “ (0 < base) ”
  &&  “ ((base + length ) <= UINT_MAX) ”
  &&  “ (gs_inputs bytes length ho hl no 2 ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as hs), (_ as ne)) retval =>
  (“ (hp_result bytes base ho hl no 2 retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End strstr2.
Module memcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void;  * void; u64], i32)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (ho: Z),
ALL (no: Z),
HoareFun ([ * void;  * void; u64], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as count))) =>
  (“ (s = (base + ho )) ”
  &&  “ (n = (base + no )) ”
  &&  “ (0 <= ho) ”
  &&  “ (0 <= no) ”
  &&  “ (0 <= count) ”
  &&  “ ((ho + count ) <= length) ”
  &&  “ ((no + count ) <= length) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as s), ((_ as n), (_ as count))) retval =>
  (“ (hp_memcmp_result bytes ho no count retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End memcmp.
Module __strnlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64], u64)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (ho: Z),
ALL (hl: Z),
HoareFun ([ * u8; u64], u64)%ctype
  (fun '((_ as s), (_ as limit)) =>
  (“ (s = (base + ho )) ”
  &&  “ (0 <= ho) ”
  &&  “ (0 <= hl) ”
  &&  “ ((ho + hl ) < length) ”
  &&  “ (hp_cstring bytes ho hl ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as s), (_ as limit)) retval =>
  (“ (gs_probe hl limit retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End __strnlen.
Module strlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8], u64)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (no: Z),
ALL (nl: Z),
HoareFun ([ * i8], u64)%ctype
  (fun s =>
  (“ (s = (base + no )) ”
  &&  “ (0 <= no) ”
  &&  “ (0 <= nl) ”
  &&  “ ((no + nl ) < length) ”
  &&  “ (hp_cstring bytes no nl ) ”
  &&  (UCharArray.full base length bytes )))
  (fun s retval =>
  (“ (retval = nl) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End strlen.
Module strchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8; i32],  * i8)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (ho: Z),
ALL (hl: Z),
HoareFun ([ * i8; i32],  * i8)%ctype
  (fun '((_ as s), (_ as c)) =>
  (“ (s = (base + ho )) ”
  &&  “ (0 <= ho) ”
  &&  “ (0 <= hl) ”
  &&  “ ((ho + hl ) < length) ”
  &&  “ (0 < c) ”
  &&  “ (c < 256) ”
  &&  “ (hp_cstring bytes ho hl ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as s), (_ as c)) retval =>
  (“ (gs_strchr bytes base ho hl c retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End strchr.
Module gs_read.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8], u8)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (index: Z),
HoareFun ([ * u8], u8)%ctype
  (fun p =>
  (“ (p = (base + index )) ”
  &&  “ (0 <= index) ”
  &&  “ (index < length) ”
  &&  “ (gs_bytes bytes ) ”
  &&  (UCharArray.full base length bytes )))
  (fun p retval =>
  (“ (retval = ((@Znth Z) (index) (bytes) (0))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End gs_read.
End Specs.

Module FnPtrSpec.
Module strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strstr" ) ) Specs.strstr.default.
End WithCEnv.
End strstr.
Module strstr_tw_bridge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strstr_tw_bridge" ) ) Specs.strstr_tw_bridge.default.
End WithCEnv.
End strstr_tw_bridge.
Module horspool_memmem_refinement.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "horspool_memmem_refinement" ) ) Specs.horspool_memmem_refinement.default.
End WithCEnv.
End horspool_memmem_refinement.
Module strstr3.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strstr3" ) ) Specs.strstr3.default.
End WithCEnv.
End strstr3.
Module strstr2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strstr2" ) ) Specs.strstr2.default.
End WithCEnv.
End strstr2.
Module memcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memcmp" ) ) Specs.memcmp.default.
End WithCEnv.
End memcmp.
Module __strnlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "__strnlen" ) ) Specs.__strnlen.default.
End WithCEnv.
End __strnlen.
Module strlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strlen" ) ) Specs.strlen.default.
End WithCEnv.
End strlen.
Module strchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strchr" ) ) Specs.strchr.default.
End WithCEnv.
End strchr.
Module gs_read.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "gs_read" ) ) Specs.gs_read.default.
End WithCEnv.
End gs_read.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
