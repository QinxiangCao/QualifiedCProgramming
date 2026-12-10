From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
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

(*----- Function memchr -----*)

Definition memchr_safety_wit_1 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s n bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memchr_safety_wit_2 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) <> c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition memchr_safety_wit_3 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) <> c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memchr_safety_wit_4 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full s n bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memchr_entail_wit_1 :=
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  (CharArray.full s n bytes )
|--
  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  (CharArray.full s n bytes )
) \/
(
forall (bytes: (@list Z)) (c: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  emp
).

Definition memchr_entail_wit_1_split_goal_1 :=
forall (bytes: (@list Z)) (c: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (bytes) (0)) <> c))
.

Definition memchr_entail_wit_2 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) <> c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
|--
  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  (CharArray.full s n bytes )
.

Definition memchr_return_wit_1 :=
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
|--
  “ (memchr_result bytes c n 0 s ) ”
  &&  (CharArray.full s n bytes )
) \/
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  TT && emp 
|--
  “ (memchr_result bytes c n 0 s ) ”
  &&  emp
).

Definition memchr_return_wit_1_split_goal_1 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (memchr_result bytes c n 0 s )
.

Definition memchr_return_wit_2 :=
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) = c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
|--
  “ (memchr_result bytes c n (s + (i * sizeof(CHAR))) s ) ”
  &&  (CharArray.full s n bytes )
) \/
(
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) = c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  TT && emp 
|--
  “ (memchr_result bytes c n (s + (i * sizeof(CHAR))) s ) ”
  &&  emp
).

Definition memchr_return_wit_2_split_goal_1 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i bytes 0) = c)) (PreH2 : (i < n)) (PreH3 : (all_ascii bytes )) (PreH4 : (((@Zlength Z) (bytes)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 127)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (memchr_result bytes c n (s + (i * sizeof(CHAR))) s )
.

Definition memchr_partial_solve_wit_1 :=
forall (bytes: (@list Z)) (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c))),
  (CharArray.full s n bytes )
|--
  “ (i < n) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (bytes) (0)) <> c)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i bytes 0))
  **  (CharArray.missing_i s i 0 n bytes )
.

(*----- Function strchr -----*)

Definition strchr_safety_wit_1 :=
forall (str: (@list Z)) (s: Z) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strchr_safety_wit_2 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strchr_safety_wit_3 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strchr_safety_wit_4 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strchr_safety_wit_5 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = 0)) (PreH2 : (valid_string str )) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)) (PreH5 : ((string_length (str)) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (str)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strchr_safety_wit_6 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c <> 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (store_string s str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strchr_entail_wit_1 :=
(
forall (str: (@list Z)) (s: Z) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  (store_string s str )
|--
  “ (valid_string str ) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (string_length (str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> c)) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> c)) ”
  &&  “ (0 <= (string_length (str))) ”
  &&  emp
).

Definition strchr_entail_wit_1_split_goal_1 :=
forall (str: (@list Z)) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (str) (0)) <> c))
.

Definition strchr_entail_wit_1_split_goal_2 :=
forall (str: (@list Z)) (c: Z)  (PreH1 : (valid_string str )) (PreH2 : (0 <= c)) (PreH3 : (c <= 127)) (PreH4 : ((string_length (str)) < INT_MAX)),
  (0 <= (string_length (str)))
.

Definition strchr_entail_wit_2 :=
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (store_string s str )
|--
  “ (valid_string str ) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ ((string_length (str)) < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (string_length (str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> c)) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> c)) ”
  &&  “ ((i + 1 ) <= (string_length (str))) ”
  &&  emp
).

Definition strchr_entail_wit_2_split_goal_1 :=
forall (str: (@list Z)) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (str) (0)) <> c))
.

Definition strchr_entail_wit_2_split_goal_2 :=
forall (str: (@list Z)) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) <> c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  ((i + 1 ) <= (string_length (str)))
.

Definition strchr_return_wit_1 :=
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c <> 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (store_string s str )
|--
  “ (strchr_result str c 0 s ) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c <> 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  TT && emp 
|--
  “ (strchr_result str c 0 s ) ”
  &&  emp
).

Definition strchr_return_wit_1_split_goal_1 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c <> 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (strchr_result str c 0 s )
.

Definition strchr_return_wit_2 :=
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c = 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (store_string s str )
|--
  “ (strchr_result str c (s + (i * sizeof(CHAR))) s ) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c = 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  TT && emp 
|--
  “ (strchr_result str 0 (s + (i * sizeof(CHAR))) s ) ”
  &&  emp
).

Definition strchr_return_wit_2_split_goal_1 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : (c = 0)) (PreH2 : ((Znth i (c_string (str)) 0) = 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (strchr_result str 0 (s + (i * sizeof(CHAR))) s )
.

Definition strchr_return_wit_3 :=
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (store_string s str )
|--
  “ (strchr_result str c (s + (i * sizeof(CHAR))) s ) ”
  &&  (store_string s str )
) \/
(
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  TT && emp 
|--
  “ (strchr_result str c (s + (i * sizeof(CHAR))) s ) ”
  &&  emp
).

Definition strchr_return_wit_3_split_goal_1 :=
forall (str: (@list Z)) (s: Z) (c: Z) (i: Z)  (PreH1 : ((Znth i (c_string (str)) 0) = c)) (PreH2 : ((Znth i (c_string (str)) 0) <> 0)) (PreH3 : (valid_string str )) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (str) (0)) <> c))),
  (strchr_result str c (s + (i * sizeof(CHAR))) s )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_memchr_safety_wit_1 : memchr_safety_wit_1.
Axiom proof_of_memchr_safety_wit_2 : memchr_safety_wit_2.
Axiom proof_of_memchr_safety_wit_3 : memchr_safety_wit_3.
Axiom proof_of_memchr_safety_wit_4 : memchr_safety_wit_4.
Axiom proof_of_memchr_entail_wit_1 : memchr_entail_wit_1.
Axiom proof_of_memchr_entail_wit_2 : memchr_entail_wit_2.
Axiom proof_of_memchr_return_wit_1 : memchr_return_wit_1.
Axiom proof_of_memchr_return_wit_2 : memchr_return_wit_2.
Axiom proof_of_memchr_partial_solve_wit_1 : memchr_partial_solve_wit_1.
Axiom proof_of_strchr_safety_wit_1 : strchr_safety_wit_1.
Axiom proof_of_strchr_safety_wit_2 : strchr_safety_wit_2.
Axiom proof_of_strchr_safety_wit_3 : strchr_safety_wit_3.
Axiom proof_of_strchr_safety_wit_4 : strchr_safety_wit_4.
Axiom proof_of_strchr_safety_wit_5 : strchr_safety_wit_5.
Axiom proof_of_strchr_safety_wit_6 : strchr_safety_wit_6.
Axiom proof_of_strchr_entail_wit_1 : strchr_entail_wit_1.
Axiom proof_of_strchr_entail_wit_2 : strchr_entail_wit_2.
Axiom proof_of_strchr_return_wit_1 : strchr_return_wit_1.
Axiom proof_of_strchr_return_wit_2 : strchr_return_wit_2.
Axiom proof_of_strchr_return_wit_3 : strchr_return_wit_3.

End VC_Correct.
