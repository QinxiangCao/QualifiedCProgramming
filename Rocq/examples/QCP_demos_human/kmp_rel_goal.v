From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.QCP_demos_human.kmp_rel_lib.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_human Require Import safeexecE_strategy_goal.
From SimpleC.EE.QCP_demos_human Require Import safeexecE_strategy_proof.

Module Specs.
Module main.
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
End main.
Module qcp_match.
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
End qcp_match.
Module constr.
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
End constr.
Module inner.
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
End inner.
Module strlen.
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
End strlen.
Module free_int_array.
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
End free_int_array.
Module malloc_int_array.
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
End malloc_int_array.
End Specs.

Module FnPtrSpec.
Module main.
Definition default : Assertion :=
  func_ptr_spec ( &( "main" ) ) Specs.main.default.
End main.
Module qcp_match.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "match" ) ) Specs.qcp_match.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "match" ) ) Specs.qcp_match.high_level_spec.
End qcp_match.
Module constr.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "constr" ) ) Specs.constr.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "constr" ) ) Specs.constr.high_level_spec.
End constr.
Module inner.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "inner" ) ) Specs.inner.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "inner" ) ) Specs.inner.bind_spec.
End inner.
Module strlen.
Definition default : Assertion :=
  func_ptr_spec ( &( "strlen" ) ) Specs.strlen.default.
End strlen.
Module free_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "free_int_array" ) ) Specs.free_int_array.default.
End free_int_array.
Module malloc_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End malloc_int_array.
End FnPtrSpec.

(*----- Function inner -----*)

Definition inner_safety_wit_1 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition inner_safety_wit_2 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) = ch)) (PreH2 : (0 <= j)) (PreH3 : (j < m)) (PreH4 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext m vnext0 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition inner_safety_wit_3 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) = ch)) (PreH2 : (0 <= j)) (PreH3 : (j < m)) (PreH4 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext m vnext0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition inner_safety_wit_4 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH2 : (0 <= j)) (PreH3 : (j < m)) (PreH4 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext m vnext0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition inner_safety_wit_5 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext m vnext0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition inner_safety_wit_6 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext m vnext0 )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition inner_safety_wit_7 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ch" ) )) # Char  |-> ch)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext m vnext0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition inner_entail_wit_1 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (ch: Z) (j: Z)  (PreH1 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
|--
  “ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
.

Definition inner_entail_wit_2 :=
(
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
|--
  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
) \/
(
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)),
  TT && emp 
|--
  “ (j < m) ”
  &&  “ (0 <= j) ”
  &&  emp
).

Definition inner_entail_wit_2_split_goal_1 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)),
  (j < m)
.

Definition inner_entail_wit_2_split_goal_2 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH2 : (m <= n)) (PreH3 : (n < INT_MAX)),
  (0 <= j)
.

Definition inner_entail_wit_3 :=
(
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  (IntArray.full vnext m vnext0 )
  **  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) ((Znth (j - 1 ) vnext0 0))) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
) \/
(
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) ((Znth (j - 1 ) vnext0 0))) X ) ”
  &&  emp
).

Definition inner_entail_wit_3_split_goal_1 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) ((Znth (j - 1 ) vnext0 0))) X )
.

Definition inner_return_wit_1 :=
(
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
|--
  “ ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) (0)) X ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < (m + 1 )) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
) \/
(
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) (0)) X ) ”
  &&  emp
).

Definition inner_return_wit_1_split_goal_1 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : (j = 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) (0)) X )
.

Definition inner_return_wit_2 :=
(
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) = ch)) (PreH2 : (0 <= j)) (PreH3 : (j < m)) (PreH4 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
|--
  “ ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) ((j + 1 ))) X ) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) < (m + 1 )) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
) \/
(
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) = ch)) (PreH2 : (0 <= j)) (PreH3 : (j < m)) (PreH4 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) ((j + 1 ))) X ) ”
  &&  emp
).

Definition inner_return_wit_2_split_goal_1 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (j: Z) (ch: Z)  (PreH1 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) = ch)) (PreH2 : (0 <= j)) (PreH3 : (j < m)) (PreH4 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH5 : (m <= n)) (PreH6 : (n < INT_MAX)),
  ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) ((j + 1 ))) X )
.

Definition inner_partial_solve_wit_1 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : (0 <= j)) (PreH2 : (j < m)) (PreH3 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH4 : (m <= n)) (PreH5 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
|--
  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((str + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i str j 0 (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
.

Definition inner_partial_solve_wit_2 :=
forall (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (Z -> (unit -> Prop))) (str: Z) (vnext: Z) (j: Z) (ch: Z)  (PreH1 : (j <> 0)) (PreH2 : ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch)) (PreH3 : (0 <= j)) (PreH4 : (j < m)) (PreH5 : ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X )) (PreH6 : (m <= n)) (PreH7 : (n < INT_MAX)),
  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )
|--
  “ (j <> 0) ”
  &&  “ ((Znth j ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) 0) <> ch) ”
  &&  “ (0 <= j) ”
  &&  “ (j < m) ”
  &&  “ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0) (vnext0) (ch) (j)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (((vnext + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) vnext0 0))
  **  (IntArray.missing_i vnext (j - 1 ) 0 m vnext0 )
  **  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
.

(*----- Function constr -----*)

Definition constr_safety_wit_1 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (retval: Z) (l: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  (IntArray.full retval n l )
  **  ((( &( "vnext" ) )) # Ptr  |-> retval)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition constr_safety_wit_2 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (retval: Z) (l: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  (IntArray.full retval n l )
  **  ((( &( "vnext" ) )) # Ptr  |-> retval)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition constr_safety_wit_3 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (retval: Z) (l: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full retval n ((@replace_Znth Z) (0) (0) (l)) )
  **  ((( &( "vnext" ) )) # Ptr  |-> retval)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition constr_safety_wit_4 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (retval: Z) (l: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  (IntArray.full retval n ((@replace_Znth Z) (0) (0) (l)) )
  **  ((( &( "vnext" ) )) # Ptr  |-> retval)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition constr_safety_wit_5 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (i: Z) (vnext: Z) (retval: Z) (a: Z) (l1: (@list Z))  (PreH1 : (l0 = ((@cons Z) (a) (l1)))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (i + 1 ))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)),
  (IntArray.full vnext (i + 1 ) ((@replace_Znth Z) (i) (retval) (((@app Z) (vnext0) (((@cons Z) (a) ((@nil Z))))))) )
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full (vnext + ((i + 1 ) * sizeof(INT))) (n - (i + 1 ) ) l1 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> retval)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "len" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition constr_safety_wit_6 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (i: Z) (vnext: Z) (retval: Z) (a: Z) (l1: (@list Z))  (PreH1 : (l0 = ((@cons Z) (a) (l1)))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (i + 1 ))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)),
  (IntArray.full vnext (i + 1 ) ((@replace_Znth Z) (i) (retval) (((@app Z) (vnext0) (((@cons Z) (a) ((@nil Z))))))) )
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full (vnext + ((i + 1 ) * sizeof(INT))) (n - (i + 1 ) ) l1 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> retval)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "len" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition constr_entail_wit_1 :=
(
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (retval: Z) (l: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  (IntArray.full retval n ((@replace_Znth Z) (0) (0) (l)) )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (vnext0: (@list Z))  (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (1) (vnext0) (0)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= 1) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full retval 1 vnext0 )
  **  (IntArray.full (retval + (1 * sizeof(INT))) (n - 1 ) l0 )
) \/
(
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (retval: Z) (l: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  (IntArray.full retval n ((@replace_Znth Z) (0) (0) (l)) )
|--
  EX (vnext0: (@list Z))  (l0: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (1) (vnext0) (0)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= 1) ”
  &&  (IntArray.full retval 1 vnext0 )
  **  (IntArray.full (retval + (1 * sizeof(INT))) (n - 1 ) l0 )
).

Definition constr_entail_wit_2 :=
(
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (i: Z) (vnext: Z) (retval: Z) (a: Z) (l1: (@list Z))  (PreH1 : (l0 = ((@cons Z) (a) (l1)))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (i + 1 ))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)),
  (IntArray.full vnext (i + 1 ) ((@replace_Znth Z) (i) (retval) (((@app Z) (vnext0) (((@cons Z) (a) ((@nil Z))))))) )
  **  (IntArray.full (vnext + ((i + 1 ) * sizeof(INT))) (n - (i + 1 ) ) l1 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (vnext0_2: (@list Z))  (l0_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) ((i + 1 )) (vnext0_2) (retval)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext (i + 1 ) vnext0_2 )
  **  (IntArray.full (vnext + ((i + 1 ) * sizeof(INT))) (n - (i + 1 ) ) l0_2 )
) \/
(
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (vnext0: (@list Z)) (l0: (@list Z)) (i: Z) (retval: Z) (a: Z) (l1: (@list Z))  (PreH1 : (l0 = ((@cons Z) (a) (l1)))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (i + 1 ))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)),
  TT && emp 
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) ((i + 1 )) (((@replace_Znth Z) (i) (retval) (((@app Z) (vnext0) (((@cons Z) (a) ((@nil Z)))))))) (retval)) X ) ”
  &&  emp
).

Definition constr_entail_wit_2_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (vnext0: (@list Z)) (l0: (@list Z)) (i: Z) (retval: Z) (a: Z) (l1: (@list Z))  (PreH1 : (l0 = ((@cons Z) (a) (l1)))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (i + 1 ))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)),
  ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) ((i + 1 )) (((@replace_Znth Z) (i) (retval) (((@app Z) (vnext0) (((@cons Z) (a) ((@nil Z)))))))) (retval)) X )
.

Definition constr_return_wit_1 :=
(
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (j: Z) (i: Z) (vnext: Z)  (PreH1 : (i >= n)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  EX (vnext_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (vnext_2)) X ) ”
  &&  (IntArray.full vnext n vnext_2 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (vnext0: (@list Z)) (l0: (@list Z)) (j: Z) (i: Z) (vnext: Z)  (PreH1 : (i >= n)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)),
  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  EX (vnext_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (vnext_2)) X ) ”
  &&  (IntArray.full vnext n vnext_2 )
).

Definition constr_partial_solve_wit_1 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
.

Definition constr_partial_solve_wit_2 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n > 0) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
.

Definition constr_partial_solve_wit_3 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (retval: Z) (l: (@list Z))  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)),
  (IntArray.full retval n l )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  (((retval + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i retval 0 0 n l )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
.

Definition constr_partial_solve_wit_4 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (j: Z) (i: Z) (vnext: Z)  (PreH1 : (i < n)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  “ (i < n) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  (((patn + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i patn i 0 (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
.

Definition constr_partial_solve_wit_5_pure :=
(
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (j: Z) (i: Z) (vnext: Z)  (PreH1 : (i < n)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z (@list Z)) (((@inner_loop Z) (0) (str) (vnext0) ((Znth i ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) 0)) (j))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0)))) X ) ”
) \/
(
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (j: Z) (i: Z) (vnext: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X )) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= i)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z (@list Z)) (((@inner_loop Z) (0) (str) (vnext0) ((Znth i ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) 0)) (j))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0)))) X ) ”
).

Definition constr_partial_solve_wit_5_pure_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (j: Z) (i: Z) (vnext: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (j <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (j >= INT_MIN)) (PreH7 : (i < n)) (PreH8 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X )) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= i)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z (@list Z)) (((@inner_loop Z) (0) (str) (vnext0) ((Znth i ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) 0)) (j))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0)))) X ) ”
.

Definition constr_partial_solve_wit_5_aux :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (j: Z) (i: Z) (vnext: Z)  (PreH1 : (i < n)) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= i)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z (@list Z)) (((@inner_loop Z) (0) (str) (vnext0) ((Znth i ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) 0)) (j))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0)))) X ) ”
  &&  “ (i <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (i < n) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop_from Z) (0) (str) (i) (vnext0) (j)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
.

Definition constr_partial_solve_wit_5 := constr_partial_solve_wit_5_pure -> constr_partial_solve_wit_5_aux.

Definition constr_partial_solve_wit_6 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (i: Z) (vnext: Z) (retval: Z)  (PreH1 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X )) (PreH2 : (0 <= retval)) (PreH3 : (retval < (i + 1 ))) (PreH4 : (i < n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= i)),
  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext i vnext0 )
  **  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  “ (i < n) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (i + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext i vnext0 )
.

Definition constr_partial_solve_wit_7 :=
forall (str: (@list Z)) (n: Z) (X: ((@list Z) -> (unit -> Prop))) (patn: Z) (vnext0: (@list Z)) (l0: (@list Z)) (i: Z) (vnext: Z) (retval: Z) (a: Z) (l1: (@list Z))  (PreH1 : (l0 = ((@cons Z) (a) (l1)))) (PreH2 : ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (i + 1 ))) (PreH5 : (i < n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= i)),
  (IntArray.full vnext (i + 1 ) ((@app Z) (vnext0) (((@cons Z) (a) ((@nil Z))))) )
  **  (IntArray.full (vnext + ((i + 1 ) * sizeof(INT))) (n - (i + 1 ) ) l1 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (l0 = ((@cons Z) (a) (l1))) ”
  &&  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@list Z))) (((@constr_loop_from_after Z) (0) (str) (i) (vnext0))) (retval)) X ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (i + 1 )) ”
  &&  “ (i < n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= i) ”
  &&  (((vnext + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i vnext i 0 (i + 1 ) ((@app Z) (vnext0) (((@cons Z) (a) ((@nil Z))))) )
  **  (IntArray.full (vnext + ((i + 1 ) * sizeof(INT))) (n - (i + 1 ) ) l1 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )
.

Definition constr_which_implies_wit_1 :=
(
forall (n: Z) (l0: (@list Z)) (i: Z) (vnext: Z)  (PreH1 : (i < n)),
  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  EX (a: Z)  (l1: (@list Z)) ,
  “ (l0 = ((@cons Z) (a) (l1))) ”
  &&  (((vnext + (i * sizeof(INT)))) # Int  |-> a)
  **  (IntArray.full (vnext + ((i + 1 ) * sizeof(INT))) (n - (i + 1 ) ) l1 )
) \/
(
forall (n: Z) (l0: (@list Z)) (i: Z) (vnext: Z)  (PreH1 : (i < n)),
  (IntArray.full (vnext + (i * sizeof(INT))) (n - i ) l0 )
|--
  EX (a: Z)  (l1: (@list Z)) ,
  “ (l0 = ((@cons Z) (a) (l1))) ”
  &&  (((vnext + (i * sizeof(INT)))) # Int  |-> a)
  **  (IntArray.full (vnext + ((i + 1 ) * sizeof(INT))) (n - (i + 1 ) ) l1 )
).

(*----- Function match -----*)

Definition match_safety_wit_1 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition match_safety_wit_2 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "patn_len" ) )) # Int  |-> n)
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  (IntArray.full vnext n vnext0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition match_safety_wit_3 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (i: Z) (retval: Z)  (PreH1 : (retval = n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
|--
  “ (((i - n ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i - n ) + 1 )) ”
.

Definition match_safety_wit_4 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (i: Z) (retval: Z)  (PreH1 : (retval = n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
|--
  “ ((i - n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - n )) ”
.

Definition match_safety_wit_5 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (i: Z) (retval: Z)  (PreH1 : (retval = n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_safety_wit_6 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition match_safety_wit_7 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_safety_wit_8 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (j: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= 0)) (PreH6 : (n > 0)) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition match_safety_wit_9 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (j: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= 0)) (PreH6 : (n > 0)) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition match_entail_wit_1 :=
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (0) (0)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (0 >= 0) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
) \/
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop)))  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (0) (0)) X ) ”
  &&  emp
).

Definition match_entail_wit_1_split_goal_1 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop)))  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (0) (0)) X )
.

Definition match_entail_wit_2 :=
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) ((i + 1 )) (retval)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  “ ((i + 1 ) >= 0) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
) \/
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (i: Z) (retval: Z)  (PreH1 : (retval <> n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  TT && emp 
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) ((i + 1 )) (retval)) X ) ”
  &&  emp
).

Definition match_entail_wit_2_split_goal_1 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (i: Z) (retval: Z)  (PreH1 : (retval <> n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) ((i + 1 )) (retval)) X )
.

Definition match_return_wit_1 :=
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (j: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= 0)) (PreH6 : (n > 0)) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  EX (ret: (@option Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) (ret)) X ) ”
  &&  “ ((-1) = (option_int_repr (ret))) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
) \/
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (j: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= 0)) (PreH6 : (n > 0)) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)),
  TT && emp 
|--
  EX (ret: (@option Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) (ret)) X ) ”
  &&  “ ((-1) = (option_int_repr (ret))) ”
  &&  emp
).

Definition match_return_wit_2 :=
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (i: Z) (retval: Z)  (PreH1 : (retval = n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (ret: (@option Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) (ret)) X ) ”
  &&  “ (((i - n ) + 1 ) = (option_int_repr (ret))) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
) \/
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (i: Z) (retval: Z)  (PreH1 : (retval = n)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit (@option Z))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i))) (retval)) X )) (PreH3 : (0 <= retval)) (PreH4 : (retval < (n + 1 ))) (PreH5 : (i < m)) (PreH6 : (n < INT_MAX)) (PreH7 : (m < INT_MAX)) (PreH8 : (i >= 0)) (PreH9 : (n > 0)) (PreH10 : (n < INT_MAX)) (PreH11 : (m < INT_MAX)),
  TT && emp 
|--
  EX (ret: (@option Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) (ret)) X ) ”
  &&  “ (((i - n ) + 1 ) = (option_int_repr (ret))) ”
  &&  emp
).

Definition match_partial_solve_wit_1 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
.

Definition match_partial_solve_wit_2 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z)  (PreH1 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0) (text0) (vnext0)) X ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
.

Definition match_partial_solve_wit_3 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (j: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= 0)) (PreH6 : (n > 0)) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ (i < m) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (i >= 0) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (((text + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i text i 0 (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
.

Definition match_partial_solve_wit_4_pure :=
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (j: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= 0)) (PreH6 : (n > 0)) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)),
  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z (@option Z)) (((@inner_loop Z) (0) (patn0) (vnext0) ((Znth i ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) 0)) (j))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i)))) X ) ”
) \/
(
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (j: Z) (i: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i < m)) (PreH10 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH11 : (n < INT_MAX)) (PreH12 : (m < INT_MAX)) (PreH13 : (i >= 0)) (PreH14 : (n > 0)) (PreH15 : (n < INT_MAX)) (PreH16 : (m < INT_MAX)),
  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z (@option Z)) (((@inner_loop Z) (0) (patn0) (vnext0) ((Znth i ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) 0)) (j))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i)))) X ) ”
).

Definition match_partial_solve_wit_4_pure_split_goal_1 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (j: Z) (i: Z)  (PreH1 : (n <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (j <= INT_MAX)) (PreH5 : (n >= INT_MIN)) (PreH6 : (m >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i < m)) (PreH10 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH11 : (n < INT_MAX)) (PreH12 : (m < INT_MAX)) (PreH13 : (i >= 0)) (PreH14 : (n > 0)) (PreH15 : (n < INT_MAX)) (PreH16 : (m < INT_MAX)),
  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "vnext" ) )) # Ptr  |-> vnext)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  ((( &( "patn" ) )) # Ptr  |-> patn)
  **  ((( &( "text_len" ) )) # Int  |-> m)
  **  ((( &( "patn_len" ) )) # Int  |-> n)
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z (@option Z)) (((@inner_loop Z) (0) (patn0) (vnext0) ((Znth i ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) 0)) (j))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i)))) X ) ”
.

Definition match_partial_solve_wit_4_aux :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: ((@option Z) -> (unit -> Prop))) (patn: Z) (text: Z) (vnext: Z) (j: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X )) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)) (PreH5 : (i >= 0)) (PreH6 : (n > 0)) (PreH7 : (n < INT_MAX)) (PreH8 : (m < INT_MAX)),
  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z (@option Z)) (((@inner_loop Z) (0) (patn0) (vnext0) ((Znth i ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) 0)) (j))) (((@match_loop_from_after Z) (0) (patn0) (text0) (vnext0) (i)))) X ) ”
  &&  “ (n <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (i < m) ”
  &&  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop_from Z) (0) (patn0) (text0) (vnext0) (i) (j)) X ) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  “ (i >= 0) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
.

Definition match_partial_solve_wit_4 := match_partial_solve_wit_4_pure -> match_partial_solve_wit_4_aux.

(*----- Function main -----*)

Definition main_entail_wit_1 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (n: Z) (m: Z) (patn: Z) (text: Z) (retval: Z) (vnext: (@list Z))  (PreH1 : ((@is_prefix_func Z) vnext patn0 )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  (IntArray.full retval n vnext )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (vnext0: (@list Z)) ,
  “ ((@is_prefix_func Z) vnext0 patn0 ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full retval n vnext0 )
.

Definition main_return_wit_1 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (n: Z) (m: Z) (patn: Z) (text: Z) (vnext0: (@list Z)) (retval: Z)  (PreH1 : (retval = (-1))) (PreH2 : ((@no_occurance Z) patn0 text0 )) (PreH3 : ((@is_prefix_func Z) vnext0 patn0 )) (PreH4 : (n > 0)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (retval = (-1)) ”
  &&  “ ((@no_occurance Z) patn0 text0 ) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
.

Definition main_return_wit_2 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (n: Z) (m: Z) (patn: Z) (text: Z) (vnext0: (@list Z)) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : ((@first_occur Z) patn0 text0 retval )) (PreH3 : ((@is_prefix_func Z) vnext0 patn0 )) (PreH4 : (n > 0)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (retval >= 0) ”
  &&  “ ((@first_occur Z) patn0 text0 retval ) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
.

Definition main_partial_solve_wit_1 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (n: Z) (m: Z) (patn: Z) (text: Z)  (PreH1 : (n > 0)) (PreH2 : (n < INT_MAX)) (PreH3 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
.

Definition main_partial_solve_wit_2 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (n: Z) (m: Z) (patn: Z) (text: Z) (vnext0: (@list Z)) (vnext: Z)  (PreH1 : ((@is_prefix_func Z) vnext0 patn0 )) (PreH2 : (n > 0)) (PreH3 : (n < INT_MAX)) (PreH4 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ ((@is_prefix_func Z) vnext0 patn0 ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  “ ((@is_prefix_func Z) vnext0 patn0 ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
.

Definition main_partial_solve_wit_3 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (n: Z) (m: Z) (patn: Z) (text: Z) (vnext0: (@list Z)) (vnext: Z) (retval: Z)  (PreH1 : (retval = (-1))) (PreH2 : ((@no_occurance Z) patn0 text0 )) (PreH3 : ((@is_prefix_func Z) vnext0 patn0 )) (PreH4 : (n > 0)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ (retval = (-1)) ”
  &&  “ ((@no_occurance Z) patn0 text0 ) ”
  &&  “ ((@is_prefix_func Z) vnext0 patn0 ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full vnext n vnext0 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
.

Definition main_partial_solve_wit_4 :=
forall (patn0: (@list Z)) (text0: (@list Z)) (n: Z) (m: Z) (patn: Z) (text: Z) (vnext0: (@list Z)) (vnext: Z) (retval: Z)  (PreH1 : (retval >= 0)) (PreH2 : ((@first_occur Z) patn0 text0 retval )) (PreH3 : ((@is_prefix_func Z) vnext0 patn0 )) (PreH4 : (n > 0)) (PreH5 : (n < INT_MAX)) (PreH6 : (m < INT_MAX)),
  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 )
|--
  “ (retval >= 0) ”
  &&  “ ((@first_occur Z) patn0 text0 retval ) ”
  &&  “ ((@is_prefix_func Z) vnext0 patn0 ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (IntArray.full vnext n vnext0 )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
.

(* Shallow FunAssertion specs for match. *)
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

Definition match_low_level_spec_entail_high_level_spec :=
forall (patn0: (@list Z)) (text0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (patn: Z) (text: Z) (vnext: Z) ,
  (“ ((@is_prefix_func Z) vnext0 patn0 ) ”
  &&  “ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (m < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (patn0) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m + 1 ) ((@app Z) (text0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n vnext0 ))
|--
EX (patn0_2: (@list Z)) (text0_2: (@list Z)) (vnext0_2: (@list Z)) (n_2: Z) (m_2: Z) (X: ((@option Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@option Z)) (@ATrue unit) ((@match_loop Z) (0) (patn0_2) (text0_2) (vnext0_2)) X ) ”
  &&  “ (n_2 > 0) ”
  &&  “ (n_2 < INT_MAX) ”
  &&  “ (m_2 < INT_MAX) ”
  &&  (CharArray.full patn (n_2 + 1 ) ((@app Z) (patn0_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m_2 + 1 ) ((@app Z) (text0_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n_2 vnext0_2 ))
  **
  (ALL (retval: Z),
  (EX (ret: (@option Z)) ,
  “ ((@safeExec unit (@option Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@option Z)) (ret)) X ) ”
  &&  “ (retval = (option_int_repr (ret))) ”
  &&  (CharArray.full patn (n_2 + 1 ) ((@app Z) (patn0_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full text (m_2 + 1 ) ((@app Z) (text0_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext n_2 vnext0_2 ))
  -*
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
.

(* Shallow FunAssertion specs for constr. *)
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

Definition constr_low_level_spec_entail_high_level_spec :=
forall (str: (@list Z)) (n: Z) (patn: Z) ,
  (“ (n > 0) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) ))
|--
EX (str_2: (@list Z)) (n_2: Z) (X: ((@list Z) -> (unit -> Prop))) ,
  (“ ((@safeExec unit (@list Z)) (@ATrue unit) ((@constr_loop Z) (0) (str_2)) X ) ”
  &&  “ (n_2 > 0) ”
  &&  “ (n_2 < INT_MAX) ”
  &&  (CharArray.full patn (n_2 + 1 ) ((@app Z) (str_2) (((@cons Z) (0) ((@nil Z))))) ))
  **
  (ALL (retval: Z),
  (EX (vnext_2: (@list Z)) ,
  “ ((@safeExec unit (@list Z)) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ (@list Z)) (vnext_2)) X ) ”
  &&  (IntArray.full retval n_2 vnext_2 )
  **  (CharArray.full patn (n_2 + 1 ) ((@app Z) (str_2) (((@cons Z) (0) ((@nil Z))))) ))
  -*
  (EX (vnext: (@list Z)) ,
  “ ((@is_prefix_func Z) vnext str ) ”
  &&  (IntArray.full retval n vnext )
  **  (CharArray.full patn (n + 1 ) ((@app Z) (str) (((@cons Z) (0) ((@nil Z))))) )))
.

(* Shallow FunAssertion specs for inner. *)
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

Definition inner_low_level_spec_entail_bind_spec :=
forall (B: Type) (str0: (@list Z)) (vnext0: (@list Z)) (n: Z) (m: Z) (X: (B -> (unit -> Prop))) (f: (Z -> (@ MonadErr.M  unit B))) (str: Z) (vnext: Z) (ch: Z) (j: Z) ,
  (“ ((@safeExec unit B) (@ATrue unit) ((@Monad.bind ( MonadErr.M  unit) _ Z B) (((@inner_loop Z) (0) (str0) (vnext0) (ch) (j))) (f)) X ) ”
  &&  “ (m <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 ))
|--
EX (str0_2: (@list Z)) (vnext0_2: (@list Z)) (n_2: Z) (m_2: Z) (X_2: (Z -> (unit -> Prop))) ,
  (“ ((@safeExec unit Z) (@ATrue unit) ((@inner_loop Z) (0) (str0_2) (vnext0_2) (ch) (j)) X_2 ) ”
  &&  “ (m_2 <= n_2) ”
  &&  “ (n_2 < INT_MAX) ”
  &&  (CharArray.full str (n_2 + 1 ) ((@app Z) (str0_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m_2 vnext0_2 ))
  **
  (ALL (retval: Z),
  (“ ((@safeExec unit Z) (@ATrue unit) ((@Monad.ret ( MonadErr.M  unit) _ Z) (retval)) X_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (m_2 + 1 )) ”
  &&  (CharArray.full str (n_2 + 1 ) ((@app Z) (str0_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m_2 vnext0_2 ))
  -*
  (“ ((@safeExec unit B) (@ATrue unit) ((@applyf Z (@ MonadErr.M  unit B)) (f) (retval)) X ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < (m + 1 )) ”
  &&  (CharArray.full str (n + 1 ) ((@app Z) (str0) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full vnext m vnext0 )))
.

Module Type VC_Correct.

Include safeexecE_Strategy_Correct.

Axiom proof_of_inner_safety_wit_1 : inner_safety_wit_1.
Axiom proof_of_inner_safety_wit_2 : inner_safety_wit_2.
Axiom proof_of_inner_safety_wit_3 : inner_safety_wit_3.
Axiom proof_of_inner_safety_wit_4 : inner_safety_wit_4.
Axiom proof_of_inner_safety_wit_5 : inner_safety_wit_5.
Axiom proof_of_inner_safety_wit_6 : inner_safety_wit_6.
Axiom proof_of_inner_safety_wit_7 : inner_safety_wit_7.
Axiom proof_of_inner_entail_wit_1 : inner_entail_wit_1.
Axiom proof_of_inner_entail_wit_2 : inner_entail_wit_2.
Axiom proof_of_inner_entail_wit_3 : inner_entail_wit_3.
Axiom proof_of_inner_return_wit_1 : inner_return_wit_1.
Axiom proof_of_inner_return_wit_2 : inner_return_wit_2.
Axiom proof_of_inner_partial_solve_wit_1 : inner_partial_solve_wit_1.
Axiom proof_of_inner_partial_solve_wit_2 : inner_partial_solve_wit_2.
Axiom proof_of_constr_safety_wit_1 : constr_safety_wit_1.
Axiom proof_of_constr_safety_wit_2 : constr_safety_wit_2.
Axiom proof_of_constr_safety_wit_3 : constr_safety_wit_3.
Axiom proof_of_constr_safety_wit_4 : constr_safety_wit_4.
Axiom proof_of_constr_safety_wit_5 : constr_safety_wit_5.
Axiom proof_of_constr_safety_wit_6 : constr_safety_wit_6.
Axiom proof_of_constr_entail_wit_1 : constr_entail_wit_1.
Axiom proof_of_constr_entail_wit_2 : constr_entail_wit_2.
Axiom proof_of_constr_return_wit_1 : constr_return_wit_1.
Axiom proof_of_constr_partial_solve_wit_1 : constr_partial_solve_wit_1.
Axiom proof_of_constr_partial_solve_wit_2 : constr_partial_solve_wit_2.
Axiom proof_of_constr_partial_solve_wit_3 : constr_partial_solve_wit_3.
Axiom proof_of_constr_partial_solve_wit_4 : constr_partial_solve_wit_4.
Axiom proof_of_constr_partial_solve_wit_5_pure : constr_partial_solve_wit_5_pure.
Axiom proof_of_constr_partial_solve_wit_5 : constr_partial_solve_wit_5.
Axiom proof_of_constr_partial_solve_wit_6 : constr_partial_solve_wit_6.
Axiom proof_of_constr_partial_solve_wit_7 : constr_partial_solve_wit_7.
Axiom proof_of_constr_which_implies_wit_1 : constr_which_implies_wit_1.
Axiom proof_of_match_safety_wit_1 : match_safety_wit_1.
Axiom proof_of_match_safety_wit_2 : match_safety_wit_2.
Axiom proof_of_match_safety_wit_3 : match_safety_wit_3.
Axiom proof_of_match_safety_wit_4 : match_safety_wit_4.
Axiom proof_of_match_safety_wit_5 : match_safety_wit_5.
Axiom proof_of_match_safety_wit_6 : match_safety_wit_6.
Axiom proof_of_match_safety_wit_7 : match_safety_wit_7.
Axiom proof_of_match_safety_wit_8 : match_safety_wit_8.
Axiom proof_of_match_safety_wit_9 : match_safety_wit_9.
Axiom proof_of_match_entail_wit_1 : match_entail_wit_1.
Axiom proof_of_match_entail_wit_2 : match_entail_wit_2.
Axiom proof_of_match_return_wit_1 : match_return_wit_1.
Axiom proof_of_match_return_wit_2 : match_return_wit_2.
Axiom proof_of_match_partial_solve_wit_1 : match_partial_solve_wit_1.
Axiom proof_of_match_partial_solve_wit_2 : match_partial_solve_wit_2.
Axiom proof_of_match_partial_solve_wit_3 : match_partial_solve_wit_3.
Axiom proof_of_match_partial_solve_wit_4_pure : match_partial_solve_wit_4_pure.
Axiom proof_of_match_partial_solve_wit_4 : match_partial_solve_wit_4.
Axiom proof_of_main_entail_wit_1 : main_entail_wit_1.
Axiom proof_of_main_return_wit_1 : main_return_wit_1.
Axiom proof_of_main_return_wit_2 : main_return_wit_2.
Axiom proof_of_main_partial_solve_wit_1 : main_partial_solve_wit_1.
Axiom proof_of_main_partial_solve_wit_2 : main_partial_solve_wit_2.
Axiom proof_of_main_partial_solve_wit_3 : main_partial_solve_wit_3.
Axiom proof_of_main_partial_solve_wit_4 : main_partial_solve_wit_4.
Axiom proof_of_match_low_level_spec_entail_high_level_spec : match_low_level_spec_entail_high_level_spec.
Axiom proof_of_constr_low_level_spec_entail_high_level_spec : constr_low_level_spec_entail_high_level_spec.
Axiom proof_of_inner_low_level_spec_entail_bind_spec : inner_low_level_spec_entail_bind_spec.

End VC_Correct.
