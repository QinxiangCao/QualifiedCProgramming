From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export horspool_dynamic_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.horspool_dynamic_lib.
Local Open Scope monad.
Module Export ProgramPredicates := horspool_dynamic_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module horspool_memmem_refinement.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ * void; u64;  * void; u64],  * void)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (hayoff: Z),
ALL (needleoff: Z),
ALL (haylen: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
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
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as haystack), ((_ as hs_len), ((_ as needle), (_ as ne_len)))) retval =>
  (“ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (retval)))) X ) ”
  &&  (UCharArray.full base length bytes )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * void; u64;  * void; u64],  * void)%ctype :=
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
Module __strnlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64], u64)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (hayoff: Z),
ALL (haylen: Z),
ALL (start: Z),
HoareFun ([ * u8; u64], u64)%ctype
  (fun '((_ as s), (_ as count)) =>
  (“ (s = ((base + hayoff ) + start )) ”
  &&  “ (0 <= hayoff) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= haylen) ”
  &&  “ ((hayoff + haylen ) < length) ”
  &&  “ (hp_cstring bytes hayoff haylen ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as s), (_ as count)) retval =>
  (“ (hp_probe_result haylen start count retval ) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End __strnlen.
Module memcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8;  * u8; u64], i32)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (leftoff: Z),
ALL (rightoff: Z),
HoareFun ([ * u8;  * u8; u64], i32)%ctype
  (fun '((_ as left), ((_ as right), (_ as count))) =>
  (“ (left = (base + leftoff )) ”
  &&  “ (right = (base + rightoff )) ”
  &&  “ (0 <= leftoff) ”
  &&  “ (0 <= rightoff) ”
  &&  “ (0 <= count) ”
  &&  “ ((leftoff + count ) <= length) ”
  &&  “ ((rightoff + count ) <= length) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as left), ((_ as right), (_ as count))) retval =>
  (“ (hp_memcmp_result bytes leftoff rightoff count retval ) ”
  &&  “ (INT_MIN <= retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End memcmp.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * void; i32; u64],  * void)%ctype :=
  fun F =>
ALL (address: Z),
HoareFun ([ * void; i32; u64],  * void)%ctype
  (fun '((_ as destination), ((_ as value), (_ as count))) =>
  (“ (destination = address) ”
  &&  “ (value = 0) ”
  &&  “ (count = 256) ”
  &&  (UCharArray.undef_full address 256 )))
  (fun '((_ as destination), ((_ as value), (_ as count))) retval =>
  (“ (retval = destination) ”
  &&  (UCharArray.full address 256 ((@repeat_Z Z) (0) (256)) )))
  F.
End WithCEnv.
End memset.
Module hp_hash2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8], u64)%ctype :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (index: Z),
HoareFun ([ * u8], u64)%ctype
  (fun pointer =>
  (“ (pointer = (base + (index * sizeof(UCHAR) ) )) ”
  &&  “ (1 <= index) ”
  &&  “ (index < length) ”
  &&  (UCharArray.full base length bytes )))
  (fun pointer retval =>
  (“ (retval = (hp_hash_at (bytes) (index))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 256) ”
  &&  (UCharArray.full base length bytes )))
  F.
End WithCEnv.
End hp_hash2.
End Specs.

Module FnPtrSpec.
Module horspool_memmem_refinement.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "horspool_memmem_refinement" ) ) Specs.horspool_memmem_refinement.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "horspool_memmem_refinement" ) ) Specs.horspool_memmem_refinement.high_level_spec.
End WithCEnv.
End horspool_memmem_refinement.
Module __strnlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "__strnlen" ) ) Specs.__strnlen.default.
End WithCEnv.
End __strnlen.
Module memcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memcmp" ) ) Specs.memcmp.default.
End WithCEnv.
End memcmp.
Module memset.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End WithCEnv.
End memset.
Module hp_hash2.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "hp_hash2" ) ) Specs.hp_hash2.default.
End WithCEnv.
End hp_hash2.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition horspool_memmem_refinement_sig : FuncSig := ([ * void; u64;  * void; u64],  * void)%ctype.

Definition horspool_memmem_refinement_low_level_spec : naive_C_Rules.Spec horspool_memmem_refinement_sig :=
  fun F =>
ALL (base: Z),
ALL (length: Z),
ALL (bytes: (@list Z)),
ALL (hayoff: Z),
ALL (needleoff: Z),
ALL (haylen: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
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
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (hp_search_from (bytes) (hayoff) (haylen) (needleoff) (ne_len) (0)) X ) ”
  &&  (UCharArray.full base length bytes )))
  (fun '((_ as haystack), ((_ as hs_len), ((_ as needle), (_ as ne_len)))) retval =>
  (“ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((hp_ptr_result ((base + hayoff )) (retval)))) X ) ”
  &&  (UCharArray.full base length bytes )))
  F.

Definition horspool_memmem_refinement_high_level_spec : naive_C_Rules.Spec horspool_memmem_refinement_sig :=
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

End NamedFunctionSpecs.
