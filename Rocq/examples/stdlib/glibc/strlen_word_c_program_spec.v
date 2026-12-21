From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export strlen_word_c_program.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.strlen_word_lib.
Import StrlenLittleEndian strlen_word_lib.
Module Export ProgramPredicates := strlen_word_c_program.RecordPredicates(Snaive_C_Rules64).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module strlen_word.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition capacity_spec : Snaive_C_Rules64.Spec ([ * u8], u64)%ctype :=
  fun F =>
ALL (capacity: Z),
ALL (m: (@list Z)),
HoareFun ([ * u8], u64)%ctype
  (fun s =>
  (“ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  (ObjectString.store_string s capacity m )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string s capacity m )))
  F.
Definition exact_spec : Snaive_C_Rules64.Spec ([ * u8], u64)%ctype :=
  fun F =>
ALL (m: (@list Z)),
HoareFun ([ * u8], u64)%ctype
  (fun s =>
  (“ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + ((((@Zlength Z) (m)) + 1 ) * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= (((@Zlength Z) (m)) + 1 )) ”
  &&  (ObjectString.store_string_exact s m )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string_exact s m )))
  F.
End WithCEnv.
End strlen_word.
Module sl_first_zero.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([u64; u64], u64)%ctype :=
  fun F =>
HoareFun ([u64; u64], u64)%ctype
  (fun '((_ as w), (_ as start)) =>
  (“ (0 <= start) ”
  &&  “ (start < 8) ”
  &&  “ (0 <= w) ”
  &&  “ (w <= UINT64_MAX) ”
  &&  emp))
  (fun '((_ as w), (_ as start)) retval =>
  (“ (sl_found w start retval ) ”
  &&  emp))
  F.
End WithCEnv.
End sl_first_zero.
Module sl_load_word.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Snaive_C_Rules64.Spec ([ * u64], u64)%ctype :=
  fun F =>
ALL (s: Z),
ALL (capacity: Z),
ALL (bytes: (@list Z)),
HoareFun ([ * u64], u64)%ctype
  (fun p =>
  (“ (0 <= s) ”
  &&  “ (s <= (sl_addr (p))) ”
  &&  “ (((sl_addr (p)) + 8 ) <= (s + capacity )) ”
  &&  “ ((s + capacity ) <= UINT64_MAX) ”
  &&  “ (((sl_addr (p)) % ( 8 ) ) = 0) ”
  &&  (UCharArray.full s capacity bytes )))
  (fun p retval =>
  (“ (sl_word_matches retval bytes ((sl_addr (p)) - s ) ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= UINT64_MAX) ”
  &&  (UCharArray.full s capacity bytes )))
  F.
End WithCEnv.
End sl_load_word.
End Specs.

Module FnPtrSpec.
Module strlen_word.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition capacity_spec : Assertion :=
  func_ptr_spec ( &( "strlen_word" ) ) Specs.strlen_word.capacity_spec.
Definition exact_spec : Assertion :=
  func_ptr_spec ( &( "strlen_word" ) ) Specs.strlen_word.exact_spec.
End WithCEnv.
End strlen_word.
Module sl_first_zero.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sl_first_zero" ) ) Specs.sl_first_zero.default.
End WithCEnv.
End sl_first_zero.
Module sl_load_word.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sl_load_word" ) ) Specs.sl_load_word.default.
End WithCEnv.
End sl_load_word.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition strlen_word_sig : FuncSig := ([ * u8], u64)%ctype.

Definition strlen_word_capacity_spec : Snaive_C_Rules64.Spec strlen_word_sig :=
  fun F =>
ALL (capacity: Z),
ALL (m: (@list Z)),
HoareFun ([ * u8], u64)%ctype
  (fun s =>
  (“ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + (capacity * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= capacity) ”
  &&  (ObjectString.store_string s capacity m )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string s capacity m )))
  F.

Definition strlen_word_exact_spec : Snaive_C_Rules64.Spec strlen_word_sig :=
  fun F =>
ALL (m: (@list Z)),
HoareFun ([ * u8], u64)%ctype
  (fun s =>
  (“ (0 <= s) ”
  &&  “ ((s % ( 8 ) ) = 0) ”
  &&  “ ((s + ((((@Zlength Z) (m)) + 1 ) * sizeof(UCHAR))) <= UINT64_MAX) ”
  &&  “ ((8 * ((((@Zlength Z) (m)) ÷ 8 ) + 1 ) ) <= (((@Zlength Z) (m)) + 1 )) ”
  &&  (ObjectString.store_string_exact s m )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (m))) ”
  &&  (ObjectString.store_string_exact s m )))
  F.

End NamedFunctionSpecs.
