From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.QCP_demos_human Require Export kmp_rel_c_program.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.QCP_demos_human.kmp_rel_lib.
Module Export ProgramPredicates := kmp_rel_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module main.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (patn0: (@list Z)),
ALL (text0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * i8;  * i8], i32)%ctype
  (fun '((_ as patn), (_ as text)) =>
  (“ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as patn), (_ as text)) retval =>
(orp
  (“ (retval = (-1)) ”
  &&  “ ((@no_occurance Z) patn0 text0 ) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) ))
  (“ (retval >= 0) ”
  &&  “ ((@first_occur Z) patn0 text0 retval ) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) ))))
  F.
End WithCEnv.
End main.
Module qcp_match.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ * i8;  * i8;  * i32], i32)%ctype :=
  fun F =>
ALL (patn0: (@list Z)),
ALL (text0: (@list Z)),
ALL (vnext0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * i8;  * i8;  * i32], i32)%ctype
  (fun '((_ as patn), ((_ as text), (_ as vnext))) =>
  (“ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )))
  (fun '((_ as patn), ((_ as text), (_ as vnext))) retval =>
  (EX (ret: (@option Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) (ret)) X ) ”
  &&  “ (retval = (option_int_repr (ret))) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * i8;  * i8;  * i32], i32)%ctype :=
  fun F =>
ALL (patn0: (@list Z)),
ALL (text0: (@list Z)),
ALL (vnext0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * i8;  * i8;  * i32], i32)%ctype
  (fun '((_ as patn), ((_ as text), (_ as vnext))) =>
  (“ ((@is_prefix_func Z) vnext0 patn0 ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )))
  (fun '((_ as patn), ((_ as text), (_ as vnext))) retval =>
(orp
  (“ (retval = (-1)) ”
  &&  “ ((@no_occurance Z) patn0 text0 ) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 ))
  (“ (retval >= 0) ”
  &&  “ ((@first_occur Z) patn0 text0 retval ) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 ))))
  F.
End WithCEnv.
End qcp_match.
Module constr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ * i8],  * i32)%ctype :=
  fun F =>
ALL (str: (@list Z)),
ALL (n: Z),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * i8],  * i32)%ctype
  (fun patn =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
  (fun patn retval =>
  (EX (vnext: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (vnext)) X ) ”
  &&  (IntArray.full retval n vnext )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * i8],  * i32)%ctype :=
  fun F =>
ALL (str: (@list Z)),
ALL (n: Z),
HoareFun ([ * i8],  * i32)%ctype
  (fun patn =>
  (“ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
  (fun patn retval =>
  (EX (vnext: (@list Z)) ,
  “ ((@is_prefix_func Z) vnext str ) ”
  &&  (IntArray.full retval n vnext )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End constr.
Module inner.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : naive_C_Rules.Spec ([ * i8;  * i32; i8; i32], i32)%ctype :=
  fun F =>
ALL (str0: (@list Z)),
ALL (vnext0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
ALL (X: (Z -> (unit -> Prop))),
HoareFun ([ * i8;  * i32; i8; i32], i32)%ctype
  (fun '((_ as str), ((_ as vnext), ((_ as ch), (_ as j)))) =>
  (“ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
  (fun '((_ as str), ((_ as vnext), ((_ as ch), (_ as j)))) retval =>
  (“ ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) (retval)) X ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (m + 1 )) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
  F.
Definition bind_spec : naive_C_Rules.Spec ([ * i8;  * i32; i8; i32], i32)%ctype :=
  fun F =>
ALL B : Type,
ALL (str0: (@list Z)),
ALL (vnext0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
ALL (X: (B -> (unit -> Prop))),
ALL (f: (Z -> (@ MonadErr.M  unit B))),
HoareFun ([ * i8;  * i32; i8; i32], i32)%ctype
  (fun '((_ as str), ((_ as vnext), ((_ as ch), (_ as j)))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z B) (((@inner_loop Z) (0) (str0) (vnext0) (ch) (j))) (f)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
  (fun '((_ as str), ((_ as vnext), ((_ as ch), (_ as j)))) retval =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit B)) (f) (retval)) X ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (m + 1 )) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
  F.
End WithCEnv.
End inner.
Module strlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i8], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (n: Z),
HoareFun ([ * i8], i32)%ctype
  (fun s =>
  ((CharArray.full s (n + 1 ) ((@app Z) (l) (((@cons Z) (0) ((@nil Z))))) )))
  (fun s retval =>
  (“ (retval = n) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (l) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End WithCEnv.
End strlen.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (l: (@list Z)),
HoareFun ([ * i32], void)%ctype
  (fun a =>
  ((IntArray.full a n l )))
  (fun a (_ : unit) =>
  (TT && emp ))
  F.
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun n =>
  (“ (n > 0) ”
  &&  emp))
  (fun n retval =>
  (EX (l: (@list Z)) ,
  (IntArray.full retval n l )))
  F.
End WithCEnv.
End malloc_int_array.
End Specs.

Module FnPtrSpec.
Module main.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "main" ) ) Specs.main.default.
End WithCEnv.
End main.
Module qcp_match.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "match" ) ) Specs.qcp_match.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "match" ) ) Specs.qcp_match.high_level_spec.
End WithCEnv.
End qcp_match.
Module constr.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "constr" ) ) Specs.constr.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "constr" ) ) Specs.constr.high_level_spec.
End WithCEnv.
End constr.
Module inner.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "inner" ) ) Specs.inner.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "inner" ) ) Specs.inner.bind_spec.
End WithCEnv.
End inner.
Module strlen.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strlen" ) ) Specs.strlen.default.
End WithCEnv.
End strlen.
Module free_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End WithCEnv.
End free_int_array.
Module malloc_int_array.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End WithCEnv.
End malloc_int_array.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
Definition match_sig : FuncSig := ([ * i8;  * i8;  * i32], i32)%ctype.

Definition match_low_level_spec : naive_C_Rules.Spec match_sig :=
  fun F =>
ALL (patn0: (@list Z)),
ALL (text0: (@list Z)),
ALL (vnext0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
ALL (X: ((@option Z) -> (unit -> Prop))),
HoareFun ([ * i8;  * i8;  * i32], i32)%ctype
  (fun '((_ as patn), ((_ as text), (_ as vnext))) =>
  (“ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )))
  (fun '((_ as patn), ((_ as text), (_ as vnext))) retval =>
  (EX (ret: (@option Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) (ret)) X ) ”
  &&  “ (retval = (option_int_repr (ret))) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )))
  F.

Definition match_high_level_spec : naive_C_Rules.Spec match_sig :=
  fun F =>
ALL (patn0: (@list Z)),
ALL (text0: (@list Z)),
ALL (vnext0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
HoareFun ([ * i8;  * i8;  * i32], i32)%ctype
  (fun '((_ as patn), ((_ as text), (_ as vnext))) =>
  (“ ((@is_prefix_func Z) vnext0 patn0 ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )))
  (fun '((_ as patn), ((_ as text), (_ as vnext))) retval =>
(orp
  (“ (retval = (-1)) ”
  &&  “ ((@no_occurance Z) patn0 text0 ) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 ))
  (“ (retval >= 0) ”
  &&  “ ((@first_occur Z) patn0 text0 retval ) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 ))))
  F.

Definition constr_sig : FuncSig := ([ * i8],  * i32)%ctype.

Definition constr_low_level_spec : naive_C_Rules.Spec constr_sig :=
  fun F =>
ALL (str: (@list Z)),
ALL (n: Z),
ALL (X: ((@list Z) -> (unit -> Prop))),
HoareFun ([ * i8],  * i32)%ctype
  (fun patn =>
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
  (fun patn retval =>
  (EX (vnext: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (vnext)) X ) ”
  &&  (IntArray.full retval n vnext )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
  F.

Definition constr_high_level_spec : naive_C_Rules.Spec constr_sig :=
  fun F =>
ALL (str: (@list Z)),
ALL (n: Z),
HoareFun ([ * i8],  * i32)%ctype
  (fun patn =>
  (“ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
  (fun patn retval =>
  (EX (vnext: (@list Z)) ,
  “ ((@is_prefix_func Z) vnext str ) ”
  &&  (IntArray.full retval n vnext )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
  F.

Definition inner_sig : FuncSig := ([ * i8;  * i32; i8; i32], i32)%ctype.

Definition inner_low_level_spec : naive_C_Rules.Spec inner_sig :=
  fun F =>
ALL (str0: (@list Z)),
ALL (vnext0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
ALL (X: (Z -> (unit -> Prop))),
HoareFun ([ * i8;  * i32; i8; i32], i32)%ctype
  (fun '((_ as str), ((_ as vnext), ((_ as ch), (_ as j)))) =>
  (“ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
  (fun '((_ as str), ((_ as vnext), ((_ as ch), (_ as j)))) retval =>
  (“ ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) (retval)) X ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (m + 1 )) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
  F.

Definition inner_bind_spec : naive_C_Rules.Spec inner_sig :=
  fun F =>
ALL B : Type,
ALL (str0: (@list Z)),
ALL (vnext0: (@list Z)),
ALL (n: Z),
ALL (m: Z),
ALL (X: (B -> (unit -> Prop))),
ALL (f: (Z -> (@ MonadErr.M  unit B))),
HoareFun ([ * i8;  * i32; i8; i32], i32)%ctype
  (fun '((_ as str), ((_ as vnext), ((_ as ch), (_ as j)))) =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z B) (((@inner_loop Z) (0) (str0) (vnext0) (ch) (j))) (f)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
  (fun '((_ as str), ((_ as vnext), ((_ as ch), (_ as j)))) retval =>
  (“ ((@safeExec unit B) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit B)) (f) (retval)) X ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (m + 1 )) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
  F.

End NamedFunctionSpecs.
