From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.stdlib.musl Require Export strstr_rel_c_program.
Import naive_C_Rules64.
From SimpleC.EE.stdlib.musl.monad Require Import two_way_rel_lib.
From MonadLib Require Import MonadLib.
Export StateRelMonadErr MonadNotation.
Local Open Scope monad.
Require Import SimpleC.EE.stdlib.musl.strstr_rel_lib.
Require Import SimpleC.EE.stdlib.musl.monad.factorization_refinement.
Require Import SimpleC.EE.stdlib.musl.monad.search_cursor_refinement.
Module Export ProgramPredicates := strstr_rel_c_program.RecordPredicates(naive_C_Rules64).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules64.Spec ([ * i8;  * i8],  * i8)%ctype :=
  fun F =>
ALL (hs: (@list Z)),
ALL (ns: (@list Z)),
HoareFun ([ * i8;  * i8],  * i8)%ctype
  (fun '((_ as h), (_ as n)) =>
  (“ (0 <= ((@Zlength Z) (hs))) ”
  &&  “ (0 <= ((@Zlength Z) (ns))) ”
  &&  “ (nonzero_bytes hs ) ”
  &&  “ (nonzero_bytes ns ) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as h), (_ as n)) retval =>
  (“ (strstr_result hs ns h retval ) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End strstr.
Module twoway_strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules64.Spec ([ * u8;  * u8],  * i8)%ctype :=
  fun F =>
ALL (hs: (@list Z)),
ALL (ns: (@list Z)),
HoareFun ([ * u8;  * u8],  * i8)%ctype
  (fun '((_ as h), (_ as n)) =>
  (“ (nonzero_bytes hs ) ”
  &&  “ (nonzero_bytes ns ) ”
  &&  “ (5 <= ((@Zlength Z) (ns))) ”
  &&  “ (4 <= ((@Zlength Z) (hs))) ”
  &&  “ (((@Zlength Z) (ns)) <= UINT64_MAX) ”
  &&  “ (((@Zlength Z) (hs)) <= UINT64_MAX) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as h), (_ as n)) retval =>
  (“ (strstr_result hs ns h retval ) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End twoway_strstr.
Module fourbyte_strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules64.Spec ([ * u8;  * u8],  * i8)%ctype :=
  fun F =>
ALL (hs: (@list Z)),
ALL (ns: (@list Z)),
HoareFun ([ * u8;  * u8],  * i8)%ctype
  (fun '((_ as h), (_ as n)) =>
  (“ (nonzero_bytes hs ) ”
  &&  “ (nonzero_bytes ns ) ”
  &&  “ (((@Zlength Z) (ns)) = 4) ”
  &&  “ (4 <= ((@Zlength Z) (hs))) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as h), (_ as n)) retval =>
  (“ (strstr_result hs ns h retval ) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End fourbyte_strstr.
Module threebyte_strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules64.Spec ([ * u8;  * u8],  * i8)%ctype :=
  fun F =>
ALL (hs: (@list Z)),
ALL (ns: (@list Z)),
HoareFun ([ * u8;  * u8],  * i8)%ctype
  (fun '((_ as h), (_ as n)) =>
  (“ (nonzero_bytes hs ) ”
  &&  “ (nonzero_bytes ns ) ”
  &&  “ (((@Zlength Z) (ns)) = 3) ”
  &&  “ (3 <= ((@Zlength Z) (hs))) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as h), (_ as n)) retval =>
  (“ (strstr_result hs ns h retval ) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End threebyte_strstr.
Module twobyte_strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules64.Spec ([ * u8;  * u8],  * i8)%ctype :=
  fun F =>
ALL (hs: (@list Z)),
ALL (ns: (@list Z)),
HoareFun ([ * u8;  * u8],  * i8)%ctype
  (fun '((_ as h), (_ as n)) =>
  (“ (nonzero_bytes hs ) ”
  &&  “ (nonzero_bytes ns ) ”
  &&  “ (((@Zlength Z) (ns)) = 2) ”
  &&  “ (2 <= ((@Zlength Z) (hs))) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as h), (_ as n)) retval =>
  (“ (strstr_result hs ns h retval ) ”
  &&  (UCharArray.full h (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full n (((@Zlength Z) (ns)) + 1 ) ((@app Z) (ns) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End twobyte_strstr.
Module memchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules64.Spec ([ * void; i32; u64],  * void)%ctype :=
  fun F =>
ALL (suffix: (@list Z)),
HoareFun ([ * void; i32; u64],  * void)%ctype
  (fun '((_ as s), ((_ as c), (_ as count))) =>
  (“ (c = 0) ”
  &&  “ (nonzero_bytes suffix ) ”
  &&  (UCharArray.full s (((@Zlength Z) (suffix)) + 1 ) ((@app Z) (suffix) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), ((_ as c), (_ as count))) retval =>
  (“ (memchr_zero_result suffix s 0 count retval ) ”
  &&  (UCharArray.full s (((@Zlength Z) (suffix)) + 1 ) ((@app Z) (suffix) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End memchr.
Module memcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules64.Spec ([ * void;  * void; u64], i32)%ctype :=
  fun F =>
ALL (bytes: (@list Z)),
HoareFun ([ * void;  * void; u64], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as count))) =>
  (EX (off: Z) ,
  “ (b = (a + (off * sizeof(UCHAR)))) ”
  &&  “ (0 <= off) ”
  &&  “ ((off + count ) <= (((@Zlength Z) (bytes)) + 1 )) ”
  &&  (UCharArray.full a (((@Zlength Z) (bytes)) + 1 ) ((@app Z) (bytes) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as a), ((_ as b), (_ as count))) retval =>
  (EX (off_2: Z) ,
  “ (b = (a + (off_2 * sizeof(UCHAR)))) ”
  &&  “ (0 <= off_2) ”
  &&  “ ((off_2 + count ) <= (((@Zlength Z) (bytes)) + 1 )) ”
  &&  “ (memcmp_zero ((@app Z) (bytes) (((@cons Z) (0) ((@nil Z))))) 0 off_2 count retval ) ”
  &&  (UCharArray.full a (((@Zlength Z) (bytes)) + 1 ) ((@app Z) (bytes) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End memcmp.
Module strchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules64.Spec ([ * i8; i32],  * i8)%ctype :=
  fun F =>
ALL (hs: (@list Z)),
HoareFun ([ * i8; i32],  * i8)%ctype
  (fun '((_ as s), (_ as c)) =>
  (“ (nonzero_bytes hs ) ”
  &&  “ (0 < c) ”
  &&  “ (c < 256) ”
  &&  (UCharArray.full s (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), (_ as c)) retval =>
  (“ (strchr_result hs c s retval ) ”
  &&  (UCharArray.full s (((@Zlength Z) (hs)) + 1 ) ((@app Z) (hs) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End strchr.
End Specs.

Module FnPtrSpec.
Module strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strstr" ) ) Specs.strstr.default.
End WithCEnv.
End strstr.
Module twoway_strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "twoway_strstr" ) ) Specs.twoway_strstr.default.
End WithCEnv.
End twoway_strstr.
Module fourbyte_strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "fourbyte_strstr" ) ) Specs.fourbyte_strstr.default.
End WithCEnv.
End fourbyte_strstr.
Module threebyte_strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "threebyte_strstr" ) ) Specs.threebyte_strstr.default.
End WithCEnv.
End threebyte_strstr.
Module twobyte_strstr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "twobyte_strstr" ) ) Specs.twobyte_strstr.default.
End WithCEnv.
End twobyte_strstr.
Module memchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memchr" ) ) Specs.memchr.default.
End WithCEnv.
End memchr.
Module memcmp.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "memcmp" ) ) Specs.memcmp.default.
End WithCEnv.
End memcmp.
Module strchr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strchr" ) ) Specs.strchr.default.
End WithCEnv.
End strchr.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
