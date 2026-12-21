From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export available_h_program.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.two_way_dynamic_lib.
Module Export ProgramPredicates := available_h_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module available.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8;  * u64; u64; u64], i32)%ctype :=
  fun F =>
ALL (bytes: (@list Z)),
ALL (total: Z),
ALL (known: Z),
HoareFun ([ * u8;  * u64; u64; u64], i32)%ctype
  (fun '((_ as h), ((_ as h_l), ((_ as j), (_ as n_l)))) =>
  (“ (0 <= known) ”
  &&  “ (known <= total) ”
  &&  “ (total <= INT_MAX) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= known) ”
  &&  “ (0 < n_l) ”
  &&  “ (n_l <= INT_MAX) ”
  &&  “ (tw_nonzero_bytes bytes ) ”
  &&  ((h_l) # UInt64  |-> known)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total )))
  (fun '((_ as h), ((_ as h_l), ((_ as j), (_ as n_l)))) retval =>
(orp
  (EX (next: Z) ,
  “ (known <= next) ”
  &&  “ (next <= total) ”
  &&  “ (retval = 1) ”
  &&  “ ((j + n_l ) <= next) ”
  &&  ((h_l) # UInt64  |-> next)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total ))
  (EX (next_2: Z) ,
  “ (known <= next_2) ”
  &&  “ (next_2 <= total) ”
  &&  “ (retval = 0) ”
  &&  “ (next_2 = total) ”
  &&  “ (total < (j + n_l )) ”
  &&  ((h_l) # UInt64  |-> next_2)
  **  (UCharArray.full h total bytes )
  **  (tw_terminator h total ))))
  F.
End WithCEnv.
End available.
Module __strnlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8; u64], u64)%ctype :=
  fun F =>
ALL (base: Z),
ALL (bytes: (@list Z)),
ALL (total: Z),
ALL (offset: Z),
HoareFun ([ * u8; u64], u64)%ctype
  (fun '((_ as s), (_ as limit)) =>
  (“ (s = (base + offset )) ”
  &&  “ (0 <= offset) ”
  &&  “ (offset <= total) ”
  &&  “ (total <= INT_MAX) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= UINT64_MAX) ”
  &&  “ (tw_nonzero_bytes bytes ) ”
  &&  (UCharArray.full base total bytes )
  **  (tw_terminator base total )))
  (fun '((_ as s), (_ as limit)) retval =>
  (“ (tw_probe_result total offset limit retval ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= limit) ”
  &&  “ ((offset + retval ) <= total) ”
  &&  “ ((retval < limit) -> ((offset + retval ) = total)) ”
  &&  (UCharArray.full base total bytes )
  **  (tw_terminator base total )))
  F.
End WithCEnv.
End __strnlen.
End Specs.

Module FnPtrSpec.
Module available.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "available" ) ) Specs.available.default.
End WithCEnv.
End available.
Module __strnlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "__strnlen" ) ) Specs.__strnlen.default.
End WithCEnv.
End __strnlen.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
