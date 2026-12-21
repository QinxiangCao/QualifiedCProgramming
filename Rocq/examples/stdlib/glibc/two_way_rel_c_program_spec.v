From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.glibc Require Export two_way_rel_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.stdlib.glibc.two_way_rel_lib.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Module Export ProgramPredicates := two_way_rel_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module two_way_long_needle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ * u8; i32;  * u8; i32],  * void)%ctype :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (“ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * u8; i32;  * u8; i32],  * void)%ctype :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.
End WithCEnv.
End two_way_long_needle.
Module two_way_short_needle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ * u8; i32;  * u8; i32],  * void)%ctype :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (“ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * u8; i32;  * u8; i32],  * void)%ctype :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.
End WithCEnv.
End two_way_short_needle.
Module critical_factorization.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ * u8; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: ((Z * Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) =>
  (“ ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.
Definition bind_spec : naive_C_Rules.Spec ([ * u8; i32;  * i32], i32)%ctype :=
  fun F =>
ALL B : Type,
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: (B -> (unit -> Prop))),
ALL (f: ((Z * Z) -> (@ MonadErr.M  unit B))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) B) ((critical_factorization_prog (needle0))) (f)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit B)) (f) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.
Definition long_needle_bind_spec : naive_C_Rules.Spec ([ * u8; i32;  * i32], i32)%ctype :=
  fun F =>
ALL C : Type,
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: (C -> (unit -> Prop))),
ALL (f: ((Z * Z) -> (@ MonadErr.M  unit C))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) =>
  (“ ((@safeExec unit C) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) C) ((critical_factorization_prog (needle0))) (f)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit C) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit C)) (f) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.
End WithCEnv.
End critical_factorization.
Module memcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * u8;  * u8; i32], i32)%ctype :=
  fun F =>
ALL (base: Z),
ALL (bytes: (@list Z)),
ALL (len: Z),
ALL (off1: Z),
ALL (off2: Z),
HoareFun ([ * u8;  * u8; i32], i32)%ctype
  (fun '((_ as s1), ((_ as s2), (_ as n))) =>
  (“ (s1 = (base + (off1 * sizeof(UCHAR) ) )) ”
  &&  “ (s2 = (base + (off2 * sizeof(UCHAR) ) )) ”
  &&  “ (0 <= off1) ”
  &&  “ (0 <= off2) ”
  &&  “ (0 <= n) ”
  &&  “ ((off1 + n ) <= len) ”
  &&  “ ((off2 + n ) <= len) ”
  &&  (UCharArray.full base len bytes )))
  (fun '((_ as s1), ((_ as s2), (_ as n))) retval =>
  (“ (memcmp_result bytes off1 off2 n retval ) ”
  &&  “ (INT_MIN <= retval) ”
  &&  “ (retval <= INT_MAX) ”
  &&  (UCharArray.full base len bytes )))
  F.
End WithCEnv.
End memcmp.
End Specs.

Module FnPtrSpec.
Module two_way_long_needle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "two_way_long_needle" ) ) Specs.two_way_long_needle.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "two_way_long_needle" ) ) Specs.two_way_long_needle.high_level_spec.
End WithCEnv.
End two_way_long_needle.
Module two_way_short_needle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "two_way_short_needle" ) ) Specs.two_way_short_needle.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "two_way_short_needle" ) ) Specs.two_way_short_needle.high_level_spec.
End WithCEnv.
End two_way_short_needle.
Module critical_factorization.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "critical_factorization" ) ) Specs.critical_factorization.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "critical_factorization" ) ) Specs.critical_factorization.bind_spec.
Definition long_needle_bind_spec : Assertion :=
  func_ptr_spec ( &( "critical_factorization" ) ) Specs.critical_factorization.long_needle_bind_spec.
End WithCEnv.
End critical_factorization.
Module memcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memcmp" ) ) Specs.memcmp.default.
End WithCEnv.
End memcmp.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition two_way_long_needle_sig : FuncSig := ([ * u8; i32;  * u8; i32],  * void)%ctype.

Definition two_way_long_needle_low_level_spec : naive_C_Rules.Spec two_way_long_needle_sig :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (“ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.

Definition two_way_long_needle_high_level_spec : naive_C_Rules.Spec two_way_long_needle_sig :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (32 < needle_len) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.

Definition two_way_short_needle_sig : FuncSig := ([ * u8; i32;  * u8; i32],  * void)%ctype.

Definition two_way_short_needle_low_level_spec : naive_C_Rules.Spec two_way_short_needle_sig :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) (two_way_generic_prog (hay0) (needle0)) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (“ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))))) X ) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.

Definition two_way_short_needle_high_level_spec : naive_C_Rules.Spec two_way_short_needle_sig :=
  fun F =>
ALL (hay0: (@list Z)),
ALL (needle0: (@list Z)),
ALL (hn: Z),
ALL (nn: Z),
HoareFun ([ * u8; i32;  * u8; i32],  * void)%ctype
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) =>
  (“ (haystack_len = hn) ”
  &&  “ (needle_len = nn) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= 32) ”
  &&  “ (0 < haystack_len) ”
  &&  “ (haystack_len <= INT_MAX) ”
  &&  “ (needle_len <= haystack_len) ”
  &&  “ (haystack > 0) ”
  &&  “ (needle > 0) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  (fun '((_ as haystack), ((_ as haystack_len), ((_ as needle), (_ as needle_len)))) retval =>
  (EX (ret: (@option Z)) ,
  “ (match_post hay0 needle0 ret ) ”
  &&  “ ((uchar_ptr_option_repr (haystack) (retval) (sizeof(UCHAR))) = ret) ”
  &&  (UCharArray.full haystack haystack_len hay0 )
  **  (UCharArray.full needle needle_len needle0 )))
  F.

Definition critical_factorization_sig : FuncSig := ([ * u8; i32;  * i32], i32)%ctype.

Definition critical_factorization_low_level_spec : naive_C_Rules.Spec critical_factorization_sig :=
  fun F =>
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: ((Z * Z) -> (unit -> Prop))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) =>
  (“ ((@safeExec unit (Z * Z)) (@ATrue unit) (critical_factorization_prog (needle0)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit (Z * Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (Z * Z)) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.

Definition critical_factorization_bind_spec : naive_C_Rules.Spec critical_factorization_sig :=
  fun F =>
ALL B : Type,
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: (B -> (unit -> Prop))),
ALL (f: ((Z * Z) -> (@ MonadErr.M  unit B))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) B) ((critical_factorization_prog (needle0))) (f)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit B) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit B)) (f) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.

Definition critical_factorization_long_needle_bind_spec : naive_C_Rules.Spec critical_factorization_sig :=
  fun F =>
ALL C : Type,
ALL (needle0: (@list Z)),
ALL (n0: Z),
ALL (X: (C -> (unit -> Prop))),
ALL (f: ((Z * Z) -> (@ MonadErr.M  unit C))),
HoareFun ([ * u8; i32;  * i32], i32)%ctype
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) =>
  (“ ((@safeExec unit C) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ (Z * Z) C) ((critical_factorization_prog (needle0))) (f)) X ) ”
  &&  “ (needle_len = n0) ”
  &&  “ (0 < needle_len) ”
  &&  “ (needle_len <= INT_MAX) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |->_)))
  (fun '((_ as needle), ((_ as needle_len), (_ as period))) retval =>
  (EX (mp: Z) ,
  “ ((@safeExec unit C) (@ATrue unit) ((@applyf (Z * Z) (@ MonadErr.M  unit C)) (f) (((@maketuple Z Z) (retval) (mp)))) X ) ”
  &&  “ (critical_factorization_spec needle0 ((@maketuple Z Z) (retval) (mp)) ) ”
  &&  “ (0 < mp) ”
  &&  “ (mp <= needle_len) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < needle_len) ”
  &&  “ ((mp + retval ) <= needle_len) ”
  &&  (UCharArray.full needle needle_len needle0 )
  **  ((period) # Int  |-> mp)))
  F.

End NamedFunctionSpecs.
