From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P020_1994B_fun_game_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32], i32)%ctype :=
  fun F =>
ALL (source: (@list Z)),
ALL (target: (@list Z)),
HoareFun ([ * i8;  * i8; i32], i32)%ctype
  (fun '((_ as s), ((_ as t), (_ as n))) =>
  (“ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (source)))) -> (((Znth i source 0) = 48) \/ ((Znth i source 0) = 49))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (target)))) -> (((Znth i target 0) = 48) \/ ((Znth i target 0) = 49))) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )))
  (fun '((_ as s), ((_ as t), (_ as n))) retval =>
  (“ (Spec source target retval ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )))
  F.
End solver.
Module strncat.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype :=
  fun F =>
ALL (dst_str: (@list Z)),
ALL (src_str: (@list Z)),
HoareFun ([ * i8;  * i8; i32],  * i8)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX) ”
  &&  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (EX (out: (@list Z)) ,
  “ (strncat_result dst_str src_str n out ) ”
  &&  “ (retval = dest) ”
  &&  (store_string dest out )
  **  (CharArray.undef_seg dest ((string_length (out)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )))
  F.
End strncat.
Module strcat.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8],  * i8)%ctype :=
  fun F =>
ALL (dst_str: (@list Z)),
ALL (src_str: (@list Z)),
HoareFun ([ * i8;  * i8],  * i8)%ctype
  (fun '((_ as dest), (_ as src)) =>
  (“ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX) ”
  &&  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )))
  (fun '((_ as dest), (_ as src)) retval =>
  (“ (retval = dest) ”
  &&  (store_string dest ((@app Z) (dst_str) (src_str)) )
  **  (store_string src src_str )))
  F.
End strcat.
Module strncpy.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype :=
  fun F =>
ALL (src_str: (@list Z)),
HoareFun ([ * i8;  * i8; i32],  * i8)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.undef_full dest n )
  **  (store_string src src_str )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (EX (out: (@list Z)) ,
  “ (strncpy_content src_str n out ) ”
  &&  “ (retval = dest) ”
  &&  (CharArray.full dest n out )
  **  (store_string src src_str )))
  F.
End strncpy.
Module strcpy.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8],  * i8)%ctype :=
  fun F =>
ALL (src_str: (@list Z)),
HoareFun ([ * i8;  * i8],  * i8)%ctype
  (fun '((_ as dest), (_ as src)) =>
  (“ (valid_string src_str ) ”
  &&  “ ((string_length (src_str)) < INT_MAX) ”
  &&  (CharArray.undef_full dest ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )))
  (fun '((_ as dest), (_ as src)) retval =>
  (“ (retval = dest) ”
  &&  (store_string dest src_str )
  **  (store_string src src_str )))
  F.
End strcpy.
Module strncmp.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32], i32)%ctype :=
  fun F =>
ALL (str1: (@list Z)),
ALL (str2: (@list Z)),
HoareFun ([ * i8;  * i8; i32], i32)%ctype
  (fun '((_ as s1), ((_ as s2), (_ as n))) =>
  (“ (valid_string str1 ) ”
  &&  “ (valid_string str2 ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((string_length (str1)) < INT_MAX) ”
  &&  “ ((string_length (str2)) < INT_MAX) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )))
  (fun '((_ as s1), ((_ as s2), (_ as n))) retval =>
  (“ (strncmp_result str1 str2 n retval ) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )))
  F.
End strncmp.
Module strcmp.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (str1: (@list Z)),
ALL (str2: (@list Z)),
HoareFun ([ * i8;  * i8], i32)%ctype
  (fun '((_ as s1), (_ as s2)) =>
  (“ (valid_string str1 ) ”
  &&  “ (valid_string str2 ) ”
  &&  “ ((string_length (str1)) < INT_MAX) ”
  &&  “ ((string_length (str2)) < INT_MAX) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )))
  (fun '((_ as s1), (_ as s2)) retval =>
  (“ (strcmp_result str1 str2 retval ) ”
  &&  (store_string s1 str1 )
  **  (store_string s2 str2 )))
  F.
End strcmp.
Module strchr.
Definition default : naive_C_Rules.Spec ([ * i8; i32],  * i8)%ctype :=
  fun F =>
ALL (str: (@list Z)),
HoareFun ([ * i8; i32],  * i8)%ctype
  (fun '((_ as s), (_ as c)) =>
  (“ (valid_string str ) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  (store_string s str )))
  (fun '((_ as s), (_ as c)) retval =>
  (“ (strchr_result str c retval s ) ”
  &&  (store_string s str )))
  F.
End strchr.
Module memchr.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32],  * i8)%ctype :=
  fun F =>
ALL (bytes: (@list Z)),
HoareFun ([ * i8; i32; i32],  * i8)%ctype
  (fun '((_ as s), ((_ as c), (_ as n))) =>
  (“ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.full s n bytes )))
  (fun '((_ as s), ((_ as c), (_ as n))) retval =>
  (“ (memchr_result bytes c n retval s ) ”
  &&  (CharArray.full s n bytes )))
  F.
End memchr.
Module memset.
Definition default : naive_C_Rules.Spec ([ * i8; i32; i32],  * i8)%ctype :=
  fun F =>
HoareFun ([ * i8; i32; i32],  * i8)%ctype
  (fun '((_ as s), ((_ as c), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  (CharArray.undef_full s n )))
  (fun '((_ as s), ((_ as c), (_ as n))) retval =>
  (“ (retval = s) ”
  &&  (CharArray.full s n ((@repeat_Z Z) (c) (n)) )))
  F.
End memset.
Module memmove.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype :=
  fun F =>
ALL (bytes: (@list Z)),
ALL (memory: (@list Z)),
ALL (base: Z),
ALL (source: Z),
ALL (destination: Z),
ALL (mode: Z),
ALL (dest0: Z),
ALL (src0: Z),
ALL (n0: Z),
HoareFun ([ * i8;  * i8; i32],  * i8)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
(orp
  (“ (dest = dest0) ”
  &&  “ (src = src0) ”
  &&  “ (n = n0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= source) ”
  &&  “ (0 <= destination) ”
  &&  “ ((source + n ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src = (base + source )) ”
  &&  “ (dest = (base + destination )) ”
  &&  (CharArray.full base ((@Zlength Z) (memory)) memory ))
  (“ (dest = dest0) ”
  &&  “ (src = src0) ”
  &&  “ (n = n0) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes ))))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
(orp
  (“ (retval = dest0) ”
  &&  “ (mode = 1) ”
  &&  (CharArray.full base ((@Zlength Z) (memory)) (memmove_content (memory) (source) (destination) (n0)) ))
  (“ (retval = dest0) ”
  &&  “ (mode = 0) ”
  &&  (CharArray.full dest0 n0 bytes )
  **  (CharArray.full src0 n0 bytes ))))
  F.
End memmove.
Module memcpy.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8; i32],  * i8)%ctype :=
  fun F =>
ALL (bytes: (@list Z)),
HoareFun ([ * i8;  * i8; i32],  * i8)%ctype
  (fun '((_ as dest), ((_ as src), (_ as n))) =>
  (“ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )))
  (fun '((_ as dest), ((_ as src), (_ as n))) retval =>
  (“ (retval = dest) ”
  &&  (CharArray.full dest n bytes )
  **  (CharArray.full src n bytes )))
  F.
End memcpy.
Module strlen.
Definition default : naive_C_Rules.Spec ([ * i8], i32)%ctype :=
  fun F =>
ALL (str: (@list Z)),
HoareFun ([ * i8], i32)%ctype
  (fun s =>
  (“ (valid_string str ) ”
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  (store_string s str )))
  (fun s retval =>
  (“ (retval = (string_length (str))) ”
  &&  (store_string s str )))
  F.
End strlen.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module strncat.
Definition default : Assertion :=
  func_ptr_spec ( &( "strncat" ) ) Specs.strncat.default.
End strncat.
Module strcat.
Definition default : Assertion :=
  func_ptr_spec ( &( "strcat" ) ) Specs.strcat.default.
End strcat.
Module strncpy.
Definition default : Assertion :=
  func_ptr_spec ( &( "strncpy" ) ) Specs.strncpy.default.
End strncpy.
Module strcpy.
Definition default : Assertion :=
  func_ptr_spec ( &( "strcpy" ) ) Specs.strcpy.default.
End strcpy.
Module strncmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "strncmp" ) ) Specs.strncmp.default.
End strncmp.
Module strcmp.
Definition default : Assertion :=
  func_ptr_spec ( &( "strcmp" ) ) Specs.strcmp.default.
End strcmp.
Module strchr.
Definition default : Assertion :=
  func_ptr_spec ( &( "strchr" ) ) Specs.strchr.default.
End strchr.
Module memchr.
Definition default : Assertion :=
  func_ptr_spec ( &( "memchr" ) ) Specs.memchr.default.
End memchr.
Module memset.
Definition default : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.default.
End memset.
Module memmove.
Definition default : Assertion :=
  func_ptr_spec ( &( "memmove" ) ) Specs.memmove.default.
End memmove.
Module memcpy.
Definition default : Assertion :=
  func_ptr_spec ( &( "memcpy" ) ) Specs.memcpy.default.
End memcpy.
Module strlen.
Definition default : Assertion :=
  func_ptr_spec ( &( "strlen" ) ) Specs.strlen.default.
End strlen.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (source)))) (PreH2 : (n = ((@Zlength Z) (target)))) (PreH3 : (1 <= ((@Zlength Z) (source)))) (PreH4 : (((@Zlength Z) (source)) <= 200000)) (PreH5 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (source)))) -> (((Znth i source 0) = 48) \/ ((Znth i source 0) = 49)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (target)))) -> (((Znth i target 0) = 48) \/ ((Znth i target 0) = 49)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition solver_safety_wit_3 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ False ”
.

Definition solver_safety_wit_6 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (n = ((@Zlength Z) (target)))) (PreH6 : (1 <= ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (source)) <= 200000)) (PreH8 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ False ”
.

Definition solver_safety_wit_7 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (strncmp_result source target n retval )) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (i = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH11 : (valid_string source )) (PreH12 : (valid_string target )) (PreH13 : ((string_length (source)) = n)) (PreH14 : ((string_length (target)) = n)),
  (store_string s source )
  **  (store_string t target )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (n = ((@Zlength Z) (target)))) (PreH6 : (1 <= ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (source)) <= 200000)) (PreH8 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  ((( &( "j" ) )) # Int  |->_)
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (j < i)) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source 0) = 49)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition solver_safety_wit_10 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source 0) = 49)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (source)))) (PreH2 : (n = ((@Zlength Z) (target)))) (PreH3 : (1 <= ((@Zlength Z) (source)))) (PreH4 : (((@Zlength Z) (source)) <= 200000)) (PreH5 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (source)))) -> (((Znth i source 0) = 48) \/ ((Znth i source 0) = 49)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (target)))) -> (((Znth i target 0) = 48) \/ ((Znth i target 0) = 49)))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k source 0) = 48)) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (source)))) (PreH2 : (n = ((@Zlength Z) (target)))) (PreH3 : (1 <= ((@Zlength Z) (source)))) (PreH4 : (((@Zlength Z) (source)) <= 200000)) (PreH5 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (source)))) -> (((Znth i source 0) = 48) \/ ((Znth i source 0) = 49)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (target)))) -> (((Znth i target 0) = 48) \/ ((Znth i target 0) = 49)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k source 0) = 48)) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z)  (PreH1 : (n = ((@Zlength Z) (source)))) (PreH2 : (n = ((@Zlength Z) (target)))) (PreH3 : (1 <= ((@Zlength Z) (source)))) (PreH4 : (((@Zlength Z) (source)) <= 200000)) (PreH5 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (source)))) -> (((Znth i source 0) = 48) \/ ((Znth i source 0) = 49)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (target)))) -> (((Znth i target 0) = 48) \/ ((Znth i target 0) = 49)))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k source 0) = 48))
.

Definition solver_entail_wit_2 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k source 0) = 48)) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k source 0) = 48)) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth k source 0) = 48))
.

Definition solver_entail_wit_3 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49))) ”
  &&  “ (i = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48)) ”
  &&  “ (valid_string source ) ”
  &&  “ (valid_string target ) ”
  &&  “ ((string_length (source)) = n) ”
  &&  “ ((string_length (target)) = n) ”
  &&  (store_string s source )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (store_string t target )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((string_length (target)) = n) ”
  &&  “ ((string_length (source)) = n) ”
  &&  “ (valid_string target ) ”
  &&  “ (valid_string source ) ”
  &&  (CharArray.full t ((string_length (target)) + 1 ) (c_string (target)) )
  **  (CharArray.full s ((string_length (source)) + 1 ) (c_string (source)) )
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((string_length (target)) = n) ”
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((string_length (source)) = n) ”
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (valid_string target ) ”
.

Definition solver_entail_wit_3_split_goal_4 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (valid_string source ) ”
.

Definition solver_entail_wit_3_split_goal_spatial :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i = n)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full t ((string_length (target)) + 1 ) (c_string (target)) )
  **  (CharArray.full s ((string_length (source)) + 1 ) (c_string (source)) )
.

Definition solver_entail_wit_4 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (n = ((@Zlength Z) (target)))) (PreH6 : (1 <= ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (source)) <= 200000)) (PreH8 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i source 0) = 49) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48)) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k target 0) = 48)) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (n = ((@Zlength Z) (target)))) (PreH6 : (1 <= ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (source)) <= 200000)) (PreH8 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k target 0) = 48)) ”
  &&  “ ((Znth i source 0) = 49) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (n = ((@Zlength Z) (target)))) (PreH6 : (1 <= ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (source)) <= 200000)) (PreH8 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth k target 0) = 48))
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i <> n)) (PreH2 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (source)))) (PreH5 : (n = ((@Zlength Z) (target)))) (PreH6 : (1 <= ((@Zlength Z) (source)))) (PreH7 : (((@Zlength Z) (source)) <= 200000)) (PreH8 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  ((Znth i source 0) = 49)
.

Definition solver_entail_wit_5 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i source 0) = 49) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48)) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth k target 0) = 48)) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth k target 0) = 48)) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  forall (k : Z), (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth k target 0) = 48))
.

Definition solver_return_wit_1 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source 0) = 49)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (Spec source target 1 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z) (j: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source 0) = 49)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  TT && emp 
|--
  “ (Spec source target 1 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z) (j: Z)  (PreH1 : (j >= i)) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source 0) = 49)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (Spec source target 1 )
.

Definition solver_return_wit_2 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (Spec source target 0 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  TT && emp 
|--
  “ (Spec source target 0 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 48)) (PreH2 : (j < i)) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : ((Znth i source 0) = 49)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (Spec source target 0 )
.

Definition solver_return_wit_3 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (strncmp_result source target n retval )) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH12 : (valid_string source )) (PreH13 : (valid_string target )) (PreH14 : ((string_length (source)) = n)) (PreH15 : ((string_length (target)) = n)),
  (store_string s source )
  **  (store_string t target )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (Spec source target 0 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (strncmp_result source target n retval )) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH12 : (valid_string source )) (PreH13 : (valid_string target )) (PreH14 : ((string_length (source)) = n)) (PreH15 : ((string_length (target)) = n)),
  (CharArray.full t ((string_length (target)) + 1 ) (c_string (target)) )
  **  (CharArray.full s ((string_length (source)) + 1 ) (c_string (source)) )
|--
  “ (Spec source target 0 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_return_wit_3_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (strncmp_result source target n retval )) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH12 : (valid_string source )) (PreH13 : (valid_string target )) (PreH14 : ((string_length (source)) = n)) (PreH15 : ((string_length (target)) = n)),
  (CharArray.full t ((string_length (target)) + 1 ) (c_string (target)) )
  **  (CharArray.full s ((string_length (source)) + 1 ) (c_string (source)) )
|--
  “ (Spec source target 0 ) ”
.

Definition solver_return_wit_3_split_goal_spatial :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (strncmp_result source target n retval )) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH12 : (valid_string source )) (PreH13 : (valid_string target )) (PreH14 : ((string_length (source)) = n)) (PreH15 : ((string_length (target)) = n)),
  (CharArray.full t ((string_length (target)) + 1 ) (c_string (target)) )
  **  (CharArray.full s ((string_length (source)) + 1 ) (c_string (source)) )
|--
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_return_wit_4 :=
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (strncmp_result source target n retval )) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH12 : (valid_string source )) (PreH13 : (valid_string target )) (PreH14 : ((string_length (source)) = n)) (PreH15 : ((string_length (target)) = n)),
  (store_string s source )
  **  (store_string t target )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (Spec source target 1 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (strncmp_result source target n retval )) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH12 : (valid_string source )) (PreH13 : (valid_string target )) (PreH14 : ((string_length (source)) = n)) (PreH15 : ((string_length (target)) = n)),
  (CharArray.full t ((string_length (target)) + 1 ) (c_string (target)) )
  **  (CharArray.full s ((string_length (source)) + 1 ) (c_string (source)) )
|--
  “ (Spec source target 1 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_return_wit_4_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (strncmp_result source target n retval )) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH12 : (valid_string source )) (PreH13 : (valid_string target )) (PreH14 : ((string_length (source)) = n)) (PreH15 : ((string_length (target)) = n)),
  (CharArray.full t ((string_length (target)) + 1 ) (c_string (target)) )
  **  (CharArray.full s ((string_length (source)) + 1 ) (c_string (source)) )
|--
  “ (Spec source target 1 ) ”
.

Definition solver_return_wit_4_split_goal_spatial :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (strncmp_result source target n retval )) (PreH3 : (n = ((@Zlength Z) (source)))) (PreH4 : (n = ((@Zlength Z) (target)))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 200000)) (PreH7 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH10 : (i = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH12 : (valid_string source )) (PreH13 : (valid_string target )) (PreH14 : ((string_length (source)) = n)) (PreH15 : ((string_length (target)) = n)),
  (CharArray.full t ((string_length (target)) + 1 ) (c_string (target)) )
  **  (CharArray.full s ((string_length (source)) + 1 ) (c_string (source)) )
|--
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_1 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
.

Definition solver_partial_solve_wit_2 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z)  (PreH1 : (n = ((@Zlength Z) (source)))) (PreH2 : (n = ((@Zlength Z) (target)))) (PreH3 : (1 <= ((@Zlength Z) (source)))) (PreH4 : (((@Zlength Z) (source)) <= 200000)) (PreH5 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH8 : (i = n)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48))) (PreH10 : (valid_string source )) (PreH11 : (valid_string target )) (PreH12 : ((string_length (source)) = n)) (PreH13 : ((string_length (target)) = n)),
  (store_string s source )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (store_string t target )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (valid_string source ) ”
  &&  “ (valid_string target ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((string_length (source)) < INT_MAX) ”
  &&  “ ((string_length (target)) < INT_MAX) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49))) ”
  &&  “ (i = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth k source 0) = 48)) ”
  &&  “ (valid_string source ) ”
  &&  “ (valid_string target ) ”
  &&  “ ((string_length (source)) = n) ”
  &&  “ ((string_length (target)) = n) ”
  &&  (store_string s source )
  **  (store_string t target )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
.

Definition solver_partial_solve_wit_3 :=
forall (source: (@list Z)) (target: (@list Z)) (s: Z) (t: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (j < i)) (PreH2 : (n = ((@Zlength Z) (source)))) (PreH3 : (n = ((@Zlength Z) (target)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 200000)) (PreH6 : (((@Zlength Z) (target)) = ((@Zlength Z) (source)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : ((Znth i source 0) = 49)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48))) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48))),
  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.full t (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
|--
  “ (j < i) ”
  &&  “ (n = ((@Zlength Z) (source))) ”
  &&  “ (n = ((@Zlength Z) (target))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 200000) ”
  &&  “ (((@Zlength Z) (target)) = ((@Zlength Z) (source))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> (((Znth k source 0) = 48) \/ ((Znth k source 0) = 49))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> (((Znth k target 0) = 48) \/ ((Znth k target 0) = 49))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i source 0) = 49) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth k source 0) = 48)) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth k target 0) = 48)) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t j 0 (n + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
  **  (CharArray.undef_seg t (n + 1 ) 200005 )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
