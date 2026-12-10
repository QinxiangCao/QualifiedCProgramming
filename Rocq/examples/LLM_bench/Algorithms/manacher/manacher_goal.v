From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Algorithms.manacher.manacher_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module longestPalindrom.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i8], i32)%ctype :=
  fun F =>
ALL (str: (@list Z)),
HoareFun ([ * i8; i32;  * i8], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as output))) =>
  (“ (valid_string str ) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )))
  (fun '((_ as s), ((_ as n), (_ as output))) retval =>
  (EX (out: (@list Z)) ,
  “ (LongestPalindromeResult str out retval ) ”
  &&  (store_string s str )
  **  (CharArray.full output (retval + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg output (retval + 1 ) (n + 1 ) )))
  F.
End longestPalindrom.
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
Module longestPalindrom.
Definition default : Assertion :=
  func_ptr_spec ( &( "longestPalindrom" ) ) Specs.longestPalindrom.default.
End longestPalindrom.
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

(*----- Function longestPalindrom -----*)

Definition longestPalindrom_safety_wit_1 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_2 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_3 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_4 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "id" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_5 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "limit" ) )) # Int  |->_)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_6 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "maxLen" ) )) # Int  |->_)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_7 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "maxId" ) )) # Int  |->_)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_8 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "maxId" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_9 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "mirror" ) )) # Int  |->_)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "maxId" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_10 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "maxId" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_11 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  (IntArray.undef_full ( &( "p" ) ) 2003 )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "maxId" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_12 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  (IntArray.undef_full ( &( "p" ) ) 2003 )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "maxId" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_13 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  (((( &( "p" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "maxId" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_14 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  (((( &( "p" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "maxId" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (36 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 36) ”
.

Definition longestPalindrom_safety_wit_15 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition longestPalindrom_safety_wit_16 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition longestPalindrom_safety_wit_17 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition longestPalindrom_safety_wit_18 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_19 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (35 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 35) ”
.

Definition longestPalindrom_safety_wit_20 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (((2 * i ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 2 )) ”
.

Definition longestPalindrom_safety_wit_21 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition longestPalindrom_safety_wit_22 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition longestPalindrom_safety_wit_23 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition longestPalindrom_safety_wit_24 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) ((Znth i (c_string (str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longestPalindrom_safety_wit_25 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) ((Znth i (c_string (str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_26 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition longestPalindrom_safety_wit_27 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition longestPalindrom_safety_wit_28 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition longestPalindrom_safety_wit_29 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_30 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (35 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 35) ”
.

Definition longestPalindrom_safety_wit_31 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (((2 * i ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 2 )) ”
.

Definition longestPalindrom_safety_wit_32 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition longestPalindrom_safety_wit_33 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition longestPalindrom_safety_wit_34 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition longestPalindrom_safety_wit_35 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> ((2 * i ) + 2 ))
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_36 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> ((2 * i ) + 2 ))
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_37 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> ((2 * i ) + 2 ))
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_38 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> ((2 * i ) + 2 ))
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_39 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> ((2 * i ) + 2 ))
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_40 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> ((2 * i ) + 2 ))
  **  ((( &( "id" ) )) # Int  |-> 0)
  **  ((( &( "limit" ) )) # Int  |-> 0)
  **  ((( &( "maxLen" ) )) # Int  |-> 0)
  **  ((( &( "maxId" ) )) # Int  |-> 0)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_41 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ (((2 * id ) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * id ) - i )) ”
.

Definition longestPalindrom_safety_wit_42 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ ((2 * id ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * id )) ”
.

Definition longestPalindrom_safety_wit_43 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition longestPalindrom_safety_wit_44 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((@Forall Z) AlnumCode str )) (PreH2 : ((string_length (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (0 <= id)) (PreH9 : (id < i)) (PreH10 : (0 <= mirror)) (PreH11 : (mirror < i)) (PreH12 : (mirror = ((2 * id ) - i ))) (PreH13 : (i < limit)) (PreH14 : (limit <= len)) (PreH15 : (0 <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : (0 <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = 0)) (PreH20 : (r = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ ((limit - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limit - i )) ”
.

Definition longestPalindrom_safety_wit_45 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) >= (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ ((limit - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (limit - i )) ”
.

Definition longestPalindrom_safety_wit_46 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_47 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((@Forall Z) AlnumCode str )) (PreH2 : ((string_length (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (1 <= r)) (PreH9 : (0 <= (i - r ))) (PreH10 : ((i + r ) <= len)) (PreH11 : (0 <= id)) (PreH12 : (id < i)) (PreH13 : (0 <= limit)) (PreH14 : (limit <= len)) (PreH15 : (0 <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : (0 <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = 0)) (PreH20 : (ret = 0)) (PreH21 : (0 <= mirror)) (PreH22 : (mirror < len)) (PreH23 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((i - r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - r )) ”
.

Definition longestPalindrom_safety_wit_48 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((@Forall Z) AlnumCode str )) (PreH2 : ((string_length (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (1 <= r)) (PreH9 : (0 <= (i - r ))) (PreH10 : ((i + r ) <= len)) (PreH11 : (0 <= id)) (PreH12 : (id < i)) (PreH13 : (0 <= limit)) (PreH14 : (limit <= len)) (PreH15 : (0 <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : (0 <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = 0)) (PreH20 : (ret = 0)) (PreH21 : (0 <= mirror)) (PreH22 : (mirror < len)) (PreH23 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((i + r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + r )) ”
.

Definition longestPalindrom_safety_wit_49 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((Znth ((i + r ) - 0 ) s2_full 0) = (Znth ((i - r ) - 0 ) s2_full 0))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : (0 <= (i - r ))) (PreH11 : ((i + r ) <= len)) (PreH12 : (0 <= id)) (PreH13 : (id < i)) (PreH14 : (0 <= limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (ret = 0)) (PreH22 : (0 <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((r + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r + 1 )) ”
.

Definition longestPalindrom_safety_wit_50 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((Znth ((i + r ) - 0 ) s2_full 0) = (Znth ((i - r ) - 0 ) s2_full 0))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : (0 <= (i - r ))) (PreH11 : ((i + r ) <= len)) (PreH12 : (0 <= id)) (PreH13 : (id < i)) (PreH14 : (0 <= limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (ret = 0)) (PreH22 : (0 <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_51 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : (0 <= (i - r ))) (PreH11 : ((i + r ) <= len)) (PreH12 : (0 <= id)) (PreH13 : (id < i)) (PreH14 : (0 <= limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (ret = 0)) (PreH22 : (0 <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((i + r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + r )) ”
.

Definition longestPalindrom_safety_wit_52 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((i + r ) > limit)) (PreH2 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : (0 <= (i - r ))) (PreH12 : ((i + r ) <= len)) (PreH13 : (0 <= id)) (PreH14 : (id < i)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (0 <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : (0 <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = 0)) (PreH22 : (ret = 0)) (PreH23 : (0 <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((i + r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + r )) ”
.

Definition longestPalindrom_safety_wit_53 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((i + r ) > limit)) (PreH2 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : (0 <= (i - r ))) (PreH12 : ((i + r ) <= len)) (PreH13 : (0 <= id)) (PreH14 : (id < i)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (0 <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : (0 <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = 0)) (PreH22 : (ret = 0)) (PreH23 : (0 <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((r - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r - 1 )) ”
.

Definition longestPalindrom_safety_wit_54 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((i + r ) > limit)) (PreH2 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : (0 <= (i - r ))) (PreH12 : ((i + r ) <= len)) (PreH13 : (0 <= id)) (PreH14 : (id < i)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (0 <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : (0 <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = 0)) (PreH22 : (ret = 0)) (PreH23 : (0 <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_55 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((i + r ) <= limit)) (PreH2 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : (0 <= (i - r ))) (PreH12 : ((i + r ) <= len)) (PreH13 : (0 <= id)) (PreH14 : (id < i)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (0 <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : (0 <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = 0)) (PreH22 : (ret = 0)) (PreH23 : (0 <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((r - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (r - 1 )) ”
.

Definition longestPalindrom_safety_wit_56 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((i + r ) <= limit)) (PreH2 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i < len)) (PreH10 : (1 <= r)) (PreH11 : (0 <= (i - r ))) (PreH12 : ((i + r ) <= len)) (PreH13 : (0 <= id)) (PreH14 : (id < i)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (0 <= maxLen)) (PreH18 : (maxLen <= n)) (PreH19 : (0 <= maxId)) (PreH20 : (maxId < len)) (PreH21 : (j = 0)) (PreH22 : (ret = 0)) (PreH23 : (0 <= mirror)) (PreH24 : (mirror < len)) (PreH25 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_57 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "maxId" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_58 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "maxId" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_59 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_60 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_61 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "maxId" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_62 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "maxId" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_63 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_64 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_65 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "maxId" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longestPalindrom_safety_wit_66 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "maxId" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_67 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "maxId" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longestPalindrom_safety_wit_68 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> (r - 1 ))
  **  ((( &( "maxId" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_69 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longestPalindrom_safety_wit_70 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> i)
  **  ((( &( "limit" ) )) # Int  |-> (i + r ))
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_71 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longestPalindrom_safety_wit_72 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "r" ) )) # Int  |-> 0)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "mirror" ) )) # Int  |-> 0)
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_73 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= len)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= len)) (PreH13 : (0 <= maxLen)) (PreH14 : (maxLen <= n)) (PreH15 : (0 <= maxId)) (PreH16 : (maxId < len)) (PreH17 : (j = 0)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_safety_wit_74 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= len)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= len)) (PreH13 : (0 <= maxLen)) (PreH14 : (maxLen <= n)) (PreH15 : (0 <= maxId)) (PreH16 : (maxId < len)) (PreH17 : (j = 0)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ ((maxId - maxLen ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (maxId - maxLen )) ”
.

Definition longestPalindrom_safety_wit_75 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (len = ((2 * n ) + 2 ))) (PreH4 : (1 <= maxLen)) (PreH5 : (maxLen <= n)) (PreH6 : (0 <= (maxId - maxLen ))) (PreH7 : ((maxId + maxLen ) < len)) (PreH8 : ((maxId - maxLen ) <= i)) (PreH9 : (i <= ((maxId + maxLen ) + 1 ))) (PreH10 : (0 <= j)) (PreH11 : (j <= maxLen)) (PreH12 : (0 <= id)) (PreH13 : (id < len)) (PreH14 : (0 <= limit)) (PreH15 : (limit <= len)) (PreH16 : (r = 0)) (PreH17 : (mirror = 0)) (PreH18 : (ret = 0)) (PreH19 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH20 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s str )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ ((maxId + maxLen ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (maxId + maxLen )) ”
.

Definition longestPalindrom_safety_wit_76 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i <= (maxId + maxLen ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n ) + 2 ))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : (0 <= (maxId - maxLen ))) (PreH8 : ((maxId + maxLen ) < len)) (PreH9 : ((maxId - maxLen ) <= i)) (PreH10 : (i <= ((maxId + maxLen ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= maxLen)) (PreH13 : (0 <= id)) (PreH14 : (id < len)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = 0)) (PreH18 : (mirror = 0)) (PreH19 : (ret = 0)) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ (35 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 35) ”
.

Definition longestPalindrom_safety_wit_77 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.full output (j + 1 ) ((@app Z) (out_prefix) (((@cons Z) ((Znth (i - 0 ) s2_full 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition longestPalindrom_safety_wit_78 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.full output (j + 1 ) ((@app Z) (out_prefix) (((@cons Z) ((Znth (i - 0 ) s2_full 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_79 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.full output (j + 1 ) ((@app Z) (out_prefix) (((@cons Z) ((Znth (i - 0 ) s2_full 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longestPalindrom_safety_wit_80 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.full output (j + 1 ) ((@app Z) (out_prefix) (((@cons Z) ((Znth (i - 0 ) s2_full 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_81 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) = 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longestPalindrom_safety_wit_82 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) = 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longestPalindrom_safety_wit_83 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (out_prefix: (@list Z)) (j: Z) (maxLen: Z) (i: Z) (maxId: Z) (len: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (j = maxLen)) (PreH2 : (1 <= maxLen)) (PreH3 : (maxLen <= n)) (PreH4 : (n <= 1000)) (PreH5 : (i = ((maxId + maxLen ) + 1 ))) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (0 <= id)) (PreH8 : (id < len)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= len)) (PreH11 : (r = 0)) (PreH12 : (mirror = 0)) (PreH13 : (ret = 0)) (PreH14 : (LongestPalindromeResult str out_prefix maxLen )),
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "maxLen" ) )) # Int  |-> maxLen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "maxId" ) )) # Int  |-> maxId)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "id" ) )) # Int  |-> id)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "mirror" ) )) # Int  |-> mirror)
  **  ((( &( "ret" ) )) # Int  |-> ret)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string s str )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (IntArray.undef_full ( &( "p" ) ) 2003 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longestPalindrom_entail_wit_1 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  (((( &( "s2" ) ) + (0 * sizeof(CHAR)))) # Char  |-> 36)
  **  (CharArray.undef_seg ( &( "s2" ) ) 1 2003 )
  **  (((( &( "p" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  EX (s2_pre: (@list Z))  (p_pre: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (ManacherTransformedPrefix str s2_pre 0 ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * 0 ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * 0 ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
) \/
(
forall (str: (@list Z)) (n: Z)  (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (valid_string str )) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)),
  (((( &( "s2" ) ) + (0 * sizeof(CHAR)))) # Char  |-> 36)
  **  (((( &( "p" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
|--
  EX (s2_pre: (@list Z))  (p_pre: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (ManacherTransformedPrefix str s2_pre 0 ) ”
  &&  (CharArray.seg ( &( "s2" ) ) 0 ((2 * 0 ) + 1 ) s2_pre )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
).

Definition longestPalindrom_entail_wit_2 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) ((Znth i (c_string (str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  EX (s2_pre_2: (@list Z))  (p_pre_2: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (j = 0) ”
  &&  “ (len = 0) ”
  &&  “ (id = 0) ”
  &&  “ (limit = 0) ”
  &&  “ (maxLen = 0) ”
  &&  “ (maxId = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherTransformedPrefix str s2_pre_2 (i + 1 ) ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * (i + 1 ) ) + 1 ) s2_pre_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * (i + 1 ) ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre_2 )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) ((Znth i (c_string (str)) 0)) ((@nil Z))))) )
|--
  EX (s2_pre_2: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (j = 0) ”
  &&  “ (len = 0) ”
  &&  “ (id = 0) ”
  &&  “ (limit = 0) ”
  &&  “ (maxLen = 0) ”
  &&  “ (maxId = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherTransformedPrefix str s2_pre_2 (i + 1 ) ) ”
  &&  (CharArray.seg ( &( "s2" ) ) 0 ((2 * (i + 1 ) ) + 1 ) s2_pre_2 )
).

Definition longestPalindrom_entail_wit_3 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((((2 * i ) + 1 ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  EX (s2_full: (@list Z))  (p_cur: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((2 * i ) + 2 ) = ((2 * n ) + 2 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((2 * i ) + 2 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((2 * i ) + 2 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < ((2 * i ) + 2 )) ”
  &&  “ (j = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full ((2 * i ) + 2 ) p_cur 1 0 0 0 0 ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 2 ) + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 2 ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 ((((2 * i ) + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (s2_full: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (((2 * i ) + 2 ) = ((2 * n ) + 2 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((2 * i ) + 2 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((2 * i ) + 2 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < ((2 * i ) + 2 )) ”
  &&  “ (j = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full ((2 * i ) + 2 ) p_pre 1 0 0 0 0 ) ”
  &&  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 2 ) + 1 ) s2_full )
).

Definition longestPalindrom_entail_wit_4 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_cur_2: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= ((2 * id ) - i )) ”
  &&  “ (((2 * id ) - i ) < i) ”
  &&  “ (((2 * id ) - i ) = ((2 * id ) - i )) ”
  &&  “ (i < limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (r = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full_2 len p_cur_2 i id limit maxId maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur_2 )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  TT && emp 
|--
  “ (0 <= ((2 * id ) - i )) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_4_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (0 <= ((2 * id ) - i ))
.

Definition longestPalindrom_entail_wit_5_1 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) < (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) ((@app Z) (p_cur) (((@cons Z) ((Znth (mirror - 0 ) p_cur 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_written: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (1 <= (Znth (mirror - 0 ) p_cur 0)) ”
  &&  “ (0 <= (i - (Znth (mirror - 0 ) p_cur 0) )) ”
  &&  “ ((i + (Znth (mirror - 0 ) p_cur 0) ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < len) ”
  &&  “ (ExpansionLoopState str s2_full_2 len p_written i (Znth (mirror - 0 ) p_cur 0) id limit maxId maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) < (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  TT && emp 
|--
  “ (ExpansionLoopState str s2_full ((2 * n ) + 2 ) ((@app Z) (p_cur) (((@cons Z) ((Znth (((2 * id ) - i ) - 0 ) p_cur 0)) ((@nil Z))))) i (Znth (((2 * id ) - i ) - 0 ) p_cur 0) id limit maxId maxLen ) ”
  &&  “ (0 <= (i - (Znth (((2 * id ) - i ) - 0 ) p_cur 0) )) ”
  &&  “ (1 <= (Znth (((2 * id ) - i ) - 0 ) p_cur 0)) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_5_1_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) < (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (ExpansionLoopState str s2_full ((2 * n ) + 2 ) ((@app Z) (p_cur) (((@cons Z) ((Znth (((2 * id ) - i ) - 0 ) p_cur 0)) ((@nil Z))))) i (Znth (((2 * id ) - i ) - 0 ) p_cur 0) id limit maxId maxLen )
.

Definition longestPalindrom_entail_wit_5_1_split_goal_2 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) < (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (0 <= (i - (Znth (((2 * id ) - i ) - 0 ) p_cur 0) ))
.

Definition longestPalindrom_entail_wit_5_1_split_goal_3 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) < (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (1 <= (Znth (((2 * id ) - i ) - 0 ) p_cur 0))
.

Definition longestPalindrom_entail_wit_5_2 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) >= (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) ((@app Z) (p_cur) (((@cons Z) ((limit - i )) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_written: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (1 <= (limit - i )) ”
  &&  “ (0 <= (i - (limit - i ) )) ”
  &&  “ ((i + (limit - i ) ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < len) ”
  &&  “ (ExpansionLoopState str s2_full_2 len p_written i (limit - i ) id limit maxId maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) >= (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  TT && emp 
|--
  “ (ExpansionLoopState str s2_full ((2 * n ) + 2 ) ((@app Z) (p_cur) (((@cons Z) ((limit - i )) ((@nil Z))))) i (limit - i ) id limit maxId maxLen ) ”
  &&  “ (0 <= (i - (limit - i ) )) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_5_2_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) >= (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (ExpansionLoopState str s2_full ((2 * n ) + 2 ) ((@app Z) (p_cur) (((@cons Z) ((limit - i )) ((@nil Z))))) i (limit - i ) id limit maxId maxLen )
.

Definition longestPalindrom_entail_wit_5_2_split_goal_2 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) >= (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (0 <= (i - (limit - i ) ))
.

Definition longestPalindrom_entail_wit_5_3 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) ((@app Z) (p_cur) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_written: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < len) ”
  &&  “ (ExpansionLoopState str s2_full_2 len p_written i 1 id limit maxId maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  TT && emp 
|--
  “ (ExpansionLoopState str s2_full ((2 * n ) + 2 ) ((@app Z) (p_cur) (((@cons Z) (1) ((@nil Z))))) i 1 id limit maxId maxLen ) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_5_3_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (ExpansionLoopState str s2_full ((2 * n ) + 2 ) ((@app Z) (p_cur) (((@cons Z) (1) ((@nil Z))))) i 1 id limit maxId maxLen )
.

Definition longestPalindrom_entail_wit_6 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((Znth ((i + r ) - 0 ) s2_full 0) = (Znth ((i - r ) - 0 ) s2_full 0))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : (0 <= (i - r ))) (PreH11 : ((i + r ) <= len)) (PreH12 : (0 <= id)) (PreH13 : (id < i)) (PreH14 : (0 <= limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (ret = 0)) (PreH22 : (0 <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (IntArray.full ( &( "p" ) ) (i + 1 ) ((@replace_Znth Z) (i) ((r + 1 )) (p_written)) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_written_2: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (1 <= (r + 1 )) ”
  &&  “ (0 <= (i - (r + 1 ) )) ”
  &&  “ ((i + (r + 1 ) ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < len) ”
  &&  “ (ExpansionLoopState str s2_full_2 len p_written_2 i (r + 1 ) id limit maxId maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written_2 )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((Znth ((i + r ) - 0 ) s2_full 0) = (Znth ((i - r ) - 0 ) s2_full 0))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : (0 <= (i - r ))) (PreH11 : ((i + r ) <= len)) (PreH12 : (0 <= id)) (PreH13 : (id < i)) (PreH14 : (0 <= limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (ret = 0)) (PreH22 : (0 <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (IntArray.full ( &( "p" ) ) (i + 1 ) ((@replace_Znth Z) (i) ((r + 1 )) (p_written)) )
|--
  EX (p_written_2: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (1 <= (r + 1 )) ”
  &&  “ (0 <= (i - (r + 1 ) )) ”
  &&  “ ((i + (r + 1 ) ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < len) ”
  &&  “ (ExpansionLoopState str s2_full len p_written_2 i (r + 1 ) id limit maxId maxLen ) ”
  &&  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written_2 )
).

Definition longestPalindrom_entail_wit_7_1 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_cur: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (0 <= (i + r )) ”
  &&  “ ((i + r ) <= len) ”
  &&  “ (0 <= (r - 1 )) ”
  &&  “ ((r - 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (j = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full_2 len p_cur (i + 1 ) i (i + r ) i (r - 1 ) ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  TT && emp 
|--
  “ (ManacherLoopState str s2_full ((2 * n ) + 2 ) p_written (i + 1 ) i (i + r ) i (r - 1 ) ) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_7_1_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (ManacherLoopState str s2_full ((2 * n ) + 2 ) p_written (i + 1 ) i (i + r ) i (r - 1 ) )
.

Definition longestPalindrom_entail_wit_7_2 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_cur: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < (i + 1 )) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= (r - 1 )) ”
  &&  “ ((r - 1 ) <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (j = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full_2 len p_cur (i + 1 ) id limit i (r - 1 ) ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  TT && emp 
|--
  “ (ManacherLoopState str s2_full ((2 * n ) + 2 ) p_written (i + 1 ) id limit i (r - 1 ) ) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_7_2_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen < (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (ManacherLoopState str s2_full ((2 * n ) + 2 ) p_written (i + 1 ) id limit i (r - 1 ) )
.

Definition longestPalindrom_entail_wit_7_3 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_cur: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (i + 1 )) ”
  &&  “ (0 <= (i + r )) ”
  &&  “ ((i + r ) <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full_2 len p_cur (i + 1 ) i (i + r ) maxId maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  TT && emp 
|--
  “ (ManacherLoopState str s2_full ((2 * n ) + 2 ) p_written (i + 1 ) i (i + r ) maxId maxLen ) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_7_3_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) > limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (ManacherLoopState str s2_full ((2 * n ) + 2 ) p_written (i + 1 ) i (i + r ) maxId maxLen )
.

Definition longestPalindrom_entail_wit_7_4 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_cur: (@list Z)) ,
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < (i + 1 )) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (0 = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full_2 len p_cur (i + 1 ) id limit maxId maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  TT && emp 
|--
  “ (ManacherLoopState str s2_full ((2 * n ) + 2 ) p_written (i + 1 ) id limit maxId maxLen ) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_7_4_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : (maxLen >= (r - 1 ))) (PreH2 : ((i + r ) <= limit)) (PreH3 : ((Znth ((i + r ) - 0 ) s2_full 0) <> (Znth ((i - r ) - 0 ) s2_full 0))) (PreH4 : ((@Forall Z) AlnumCode str )) (PreH5 : ((string_length (str)) = n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 1000)) (PreH8 : (len = ((2 * n ) + 2 ))) (PreH9 : (1 <= i)) (PreH10 : (i < len)) (PreH11 : (1 <= r)) (PreH12 : (0 <= (i - r ))) (PreH13 : ((i + r ) <= len)) (PreH14 : (0 <= id)) (PreH15 : (id < i)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (0 <= maxLen)) (PreH19 : (maxLen <= n)) (PreH20 : (0 <= maxId)) (PreH21 : (maxId < len)) (PreH22 : (j = 0)) (PreH23 : (ret = 0)) (PreH24 : (0 <= mirror)) (PreH25 : (mirror < len)) (PreH26 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (ManacherLoopState str s2_full ((2 * n ) + 2 ) p_written (i + 1 ) id limit maxId maxLen )
.

Definition longestPalindrom_entail_wit_8 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= len)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= len)) (PreH13 : (0 <= maxLen)) (PreH14 : (maxLen <= n)) (PreH15 : (0 <= maxId)) (PreH16 : (maxId < len)) (PreH17 : (j = 0)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_done: (@list Z))  (out_prefix: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= (maxId - maxLen )) ”
  &&  “ ((maxId + maxLen ) < len) ”
  &&  “ ((maxId - maxLen ) <= (maxId - maxLen )) ”
  &&  “ ((maxId - maxLen ) <= ((maxId + maxLen ) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (OutputCopyPrefix s2_full_2 out_prefix (maxId - maxLen ) (maxId - maxLen ) 0 ) ”
  &&  “ (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full_2)))) maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.full output 0 out_prefix )
  **  (CharArray.undef_seg output 0 (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= len)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= limit)) (PreH12 : (limit <= len)) (PreH13 : (0 <= maxLen)) (PreH14 : (maxLen <= n)) (PreH15 : (0 <= maxId)) (PreH16 : (maxId < len)) (PreH17 : (j = 0)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
|--
  EX (p_done: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= (maxId - maxLen )) ”
  &&  “ ((maxId + maxLen ) < len) ”
  &&  “ ((maxId - maxLen ) <= (maxId - maxLen )) ”
  &&  “ ((maxId - maxLen ) <= ((maxId + maxLen ) + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (OutputCopyPrefix s2_full (@nil Z) (maxId - maxLen ) (maxId - maxLen ) 0 ) ”
  &&  “ (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen ) ”
  &&  (IntArray.seg ( &( "p" ) ) 0 len p_done )
).

Definition longestPalindrom_entail_wit_9_1 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.full output (j + 1 ) ((@app Z) (out_prefix) (((@cons Z) ((Znth (i - 0 ) s2_full 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_done_2: (@list Z))  (out_prefix_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= (maxId - maxLen )) ”
  &&  “ ((maxId + maxLen ) < len) ”
  &&  “ ((maxId - maxLen ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((maxId + maxLen ) + 1 )) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= maxLen) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (OutputCopyPrefix s2_full_2 out_prefix_2 (maxId - maxLen ) (i + 1 ) (j + 1 ) ) ”
  &&  “ (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full_2)))) maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.full output (j + 1 ) out_prefix_2 )
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done_2 )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  TT && emp 
|--
  “ (OutputCopyPrefix s2_full ((@app Z) (out_prefix) (((@cons Z) ((Znth (i - 0 ) s2_full 0)) ((@nil Z))))) (maxId - maxLen ) (i + 1 ) (j + 1 ) ) ”
  &&  “ ((j + 1 ) <= maxLen) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_9_1_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (OutputCopyPrefix s2_full ((@app Z) (out_prefix) (((@cons Z) ((Znth (i - 0 ) s2_full 0)) ((@nil Z))))) (maxId - maxLen ) (i + 1 ) (j + 1 ) )
.

Definition longestPalindrom_entail_wit_9_1_split_goal_2 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  ((j + 1 ) <= maxLen)
.

Definition longestPalindrom_entail_wit_9_2 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) = 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  EX (s2_full_2: (@list Z))  (p_done_2: (@list Z))  (out_prefix_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= (maxId - maxLen )) ”
  &&  “ ((maxId + maxLen ) < len) ”
  &&  “ ((maxId - maxLen ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((maxId + maxLen ) + 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= maxLen) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (OutputCopyPrefix s2_full_2 out_prefix_2 (maxId - maxLen ) (i + 1 ) j ) ”
  &&  “ (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full_2)))) maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.full output j out_prefix_2 )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full_2 )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done_2 )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) = 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  TT && emp 
|--
  “ (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) (i + 1 ) j ) ”
  &&  emp
).

Definition longestPalindrom_entail_wit_9_2_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) = 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) (i + 1 ) j )
.

Definition longestPalindrom_entail_wit_10 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i > (maxId + maxLen ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n ) + 2 ))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : (0 <= (maxId - maxLen ))) (PreH8 : ((maxId + maxLen ) < len)) (PreH9 : ((maxId - maxLen ) <= i)) (PreH10 : (i <= ((maxId + maxLen ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= maxLen)) (PreH13 : (0 <= id)) (PreH14 : (id < len)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = 0)) (PreH18 : (mirror = 0)) (PreH19 : (ret = 0)) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (store_string s str )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  EX (out_prefix_2: (@list Z)) ,
  “ (j = maxLen) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (i = ((maxId + maxLen ) + 1 )) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (LongestPalindromeResult str out_prefix_2 maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.full output j out_prefix_2 )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (IntArray.undef_full ( &( "p" ) ) 2003 )
) \/
(
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i > (maxId + maxLen ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n ) + 2 ))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : (0 <= (maxId - maxLen ))) (PreH8 : ((maxId + maxLen ) < len)) (PreH9 : ((maxId - maxLen ) <= i)) (PreH10 : (i <= ((maxId + maxLen ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= maxLen)) (PreH13 : (0 <= id)) (PreH14 : (id < len)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = 0)) (PreH18 : (mirror = 0)) (PreH19 : (ret = 0)) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ (LongestPalindromeResult str out_prefix maxLen ) ”
  &&  “ (j = maxLen) ”
  &&  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (IntArray.undef_full ( &( "p" ) ) 2003 )
).

Definition longestPalindrom_entail_wit_10_split_goal_1 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i > (maxId + maxLen ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n ) + 2 ))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : (0 <= (maxId - maxLen ))) (PreH8 : ((maxId + maxLen ) < len)) (PreH9 : ((maxId - maxLen ) <= i)) (PreH10 : (i <= ((maxId + maxLen ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= maxLen)) (PreH13 : (0 <= id)) (PreH14 : (id < len)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = 0)) (PreH18 : (mirror = 0)) (PreH19 : (ret = 0)) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ (LongestPalindromeResult str out_prefix maxLen ) ”
.

Definition longestPalindrom_entail_wit_10_split_goal_2 :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i > (maxId + maxLen ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n ) + 2 ))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : (0 <= (maxId - maxLen ))) (PreH8 : ((maxId + maxLen ) < len)) (PreH9 : ((maxId - maxLen ) <= i)) (PreH10 : (i <= ((maxId + maxLen ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= maxLen)) (PreH13 : (0 <= id)) (PreH14 : (id < len)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = 0)) (PreH18 : (mirror = 0)) (PreH19 : (ret = 0)) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ (j = maxLen) ”
.

Definition longestPalindrom_entail_wit_10_split_goal_spatial :=
forall (str: (@list Z)) (n: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i > (maxId + maxLen ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n ) + 2 ))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : (0 <= (maxId - maxLen ))) (PreH8 : ((maxId + maxLen ) < len)) (PreH9 : ((maxId - maxLen ) <= i)) (PreH10 : (i <= ((maxId + maxLen ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= maxLen)) (PreH13 : (0 <= id)) (PreH14 : (id < len)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = 0)) (PreH18 : (mirror = 0)) (PreH19 : (ret = 0)) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (IntArray.undef_full ( &( "p" ) ) 2003 )
.

Definition longestPalindrom_return_wit_1 :=
(
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (out_prefix: (@list Z)) (j: Z) (maxLen: Z) (i: Z) (maxId: Z) (len: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (j = maxLen)) (PreH2 : (1 <= maxLen)) (PreH3 : (maxLen <= n)) (PreH4 : (n <= 1000)) (PreH5 : (i = ((maxId + maxLen ) + 1 ))) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (0 <= id)) (PreH8 : (id < len)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= len)) (PreH11 : (r = 0)) (PreH12 : (mirror = 0)) (PreH13 : (ret = 0)) (PreH14 : (LongestPalindromeResult str out_prefix maxLen )),
  (CharArray.full output (j + 1 ) ((@app Z) (out_prefix) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
|--
  EX (out: (@list Z)) ,
  “ (LongestPalindromeResult str out maxLen ) ”
  &&  (store_string s str )
  **  (CharArray.full output (maxLen + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg output (maxLen + 1 ) (n + 1 ) )
) \/
(
forall (str: (@list Z)) (n: Z) (output: Z) (out_prefix: (@list Z)) (j: Z) (maxLen: Z) (i: Z) (maxId: Z) (len: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (j = maxLen)) (PreH2 : (1 <= maxLen)) (PreH3 : (maxLen <= n)) (PreH4 : (n <= 1000)) (PreH5 : (i = ((maxId + maxLen ) + 1 ))) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (0 <= id)) (PreH8 : (id < len)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= len)) (PreH11 : (r = 0)) (PreH12 : (mirror = 0)) (PreH13 : (ret = 0)) (PreH14 : (LongestPalindromeResult str out_prefix maxLen )),
  (CharArray.full output (j + 1 ) ((@app Z) (out_prefix) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (out: (@list Z)) ,
  “ (LongestPalindromeResult str out maxLen ) ”
  &&  (CharArray.full output (maxLen + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
).

Definition longestPalindrom_partial_solve_wit_1 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  (IntArray.undef_full ( &( "p" ) ) 2003 )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (valid_string str ) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  (((( &( "p" ) ) + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (CharArray.undef_full output (n + 1 ) )
.

Definition longestPalindrom_partial_solve_wit_2 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z)  (PreH1 : (valid_string str )) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)),
  (((( &( "p" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (CharArray.undef_full output (n + 1 ) )
|--
  “ (valid_string str ) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  (((( &( "s2" ) ) + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg ( &( "s2" ) ) 1 2003 )
  **  (((( &( "p" ) ) + (0 * sizeof(INT)))) # Int  |-> 0)
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
.

Definition longestPalindrom_partial_solve_wit_3 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (i < n) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (len = 0) ”
  &&  “ (id = 0) ”
  &&  “ (limit = 0) ”
  &&  “ (maxLen = 0) ”
  &&  “ (maxId = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherTransformedPrefix str s2_pre i ) ”
  &&  (((( &( "s2" ) ) + (((2 * i ) + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
.

Definition longestPalindrom_partial_solve_wit_4 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (i < n) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (len = 0) ”
  &&  “ (id = 0) ”
  &&  “ (limit = 0) ”
  &&  “ (maxLen = 0) ”
  &&  “ (maxId = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherTransformedPrefix str s2_pre i ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i (c_string (str)) 0))
  **  (CharArray.missing_i s i 0 ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
.

Definition longestPalindrom_partial_solve_wit_5 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i < n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (i < n) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (len = 0) ”
  &&  “ (id = 0) ”
  &&  “ (limit = 0) ”
  &&  “ (maxLen = 0) ”
  &&  “ (maxId = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherTransformedPrefix str s2_pre i ) ”
  &&  (((( &( "s2" ) ) + (((2 * i ) + 2 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i ( &( "s2" ) ) ((2 * i ) + 2 ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
.

Definition longestPalindrom_partial_solve_wit_6 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (CharArray.undef_seg ( &( "s2" ) ) ((2 * i ) + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (i >= n) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (len = 0) ”
  &&  “ (id = 0) ”
  &&  “ (limit = 0) ”
  &&  “ (maxLen = 0) ”
  &&  “ (maxId = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherTransformedPrefix str s2_pre i ) ”
  &&  (((( &( "s2" ) ) + (((2 * i ) + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 ((2 * i ) + 1 ) s2_pre )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
.

Definition longestPalindrom_partial_solve_wit_7 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_pre: (@list Z)) (p_pre: (@list Z)) (i: Z) (j: Z) (len: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= n)) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (j = 0)) (PreH9 : (len = 0)) (PreH10 : (id = 0)) (PreH11 : (limit = 0)) (PreH12 : (maxLen = 0)) (PreH13 : (maxId = 0)) (PreH14 : (r = 0)) (PreH15 : (mirror = 0)) (PreH16 : (ret = 0)) (PreH17 : (ManacherTransformedPrefix str s2_pre i )),
  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
|--
  “ (i >= n) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (j = 0) ”
  &&  “ (len = 0) ”
  &&  “ (id = 0) ”
  &&  “ (limit = 0) ”
  &&  “ (maxLen = 0) ”
  &&  “ (maxId = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherTransformedPrefix str s2_pre i ) ”
  &&  (((( &( "s2" ) ) + (((2 * i ) + 2 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i ( &( "s2" ) ) ((2 * i ) + 2 ) (((2 * i ) + 1 ) + 1 ) 2003 )
  **  (CharArray.seg ( &( "s2" ) ) 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (s2_pre) (((@cons Z) (35) ((@nil Z))))) )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (IntArray.seg ( &( "p" ) ) 0 1 p_pre )
  **  (IntArray.undef_seg ( &( "p" ) ) 1 2003 )
.

Definition longestPalindrom_partial_solve_wit_8 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((@Forall Z) AlnumCode str )) (PreH2 : ((string_length (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (0 <= id)) (PreH9 : (id < i)) (PreH10 : (0 <= mirror)) (PreH11 : (mirror < i)) (PreH12 : (mirror = ((2 * id ) - i ))) (PreH13 : (i < limit)) (PreH14 : (limit <= len)) (PreH15 : (0 <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : (0 <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = 0)) (PreH20 : (r = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < i) ”
  &&  “ (mirror = ((2 * id ) - i )) ”
  &&  “ (i < limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (r = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen ) ”
  &&  (((( &( "p" ) ) + (mirror * sizeof(INT)))) # Int  |-> (Znth (mirror - 0 ) p_cur 0))
  **  (IntArray.missing_i ( &( "p" ) ) mirror 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
.

Definition longestPalindrom_partial_solve_wit_9 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) < (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ ((Znth (mirror - 0 ) p_cur 0) < (limit - i )) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < i) ”
  &&  “ (mirror = ((2 * id ) - i )) ”
  &&  “ (i < limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (r = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen ) ”
  &&  (((( &( "p" ) ) + (mirror * sizeof(INT)))) # Int  |-> (Znth (mirror - 0 ) p_cur 0))
  **  (IntArray.missing_i ( &( "p" ) ) mirror 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
.

Definition longestPalindrom_partial_solve_wit_10 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) < (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ ((Znth (mirror - 0 ) p_cur 0) < (limit - i )) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < i) ”
  &&  “ (mirror = ((2 * id ) - i )) ”
  &&  “ (i < limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (r = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen ) ”
  &&  (((( &( "p" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
.

Definition longestPalindrom_partial_solve_wit_11 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (mirror: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (ret: Z)  (PreH1 : ((Znth (mirror - 0 ) p_cur 0) >= (limit - i ))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (0 <= id)) (PreH10 : (id < i)) (PreH11 : (0 <= mirror)) (PreH12 : (mirror < i)) (PreH13 : (mirror = ((2 * id ) - i ))) (PreH14 : (i < limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (r = 0)) (PreH22 : (ret = 0)) (PreH23 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ ((Znth (mirror - 0 ) p_cur 0) >= (limit - i )) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < i) ”
  &&  “ (mirror = ((2 * id ) - i )) ”
  &&  “ (i < limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (r = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen ) ”
  &&  (((( &( "p" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
.

Definition longestPalindrom_partial_solve_wit_12 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_cur: (@list Z)) (len: Z) (i: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i >= limit)) (PreH2 : (i < len)) (PreH3 : ((@Forall Z) AlnumCode str )) (PreH4 : ((string_length (str)) = n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 1000)) (PreH7 : (len = ((2 * n ) + 2 ))) (PreH8 : (1 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= id)) (PreH11 : (id < i)) (PreH12 : (0 <= limit)) (PreH13 : (limit <= len)) (PreH14 : (0 <= maxLen)) (PreH15 : (maxLen <= n)) (PreH16 : (0 <= maxId)) (PreH17 : (maxId < len)) (PreH18 : (j = 0)) (PreH19 : (r = 0)) (PreH20 : (mirror = 0)) (PreH21 : (ret = 0)) (PreH22 : (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen )),
  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
  **  (IntArray.undef_seg ( &( "p" ) ) i 2003 )
|--
  “ (i >= limit) ”
  &&  “ (i < len) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (ManacherLoopState str s2_full len p_cur i id limit maxId maxLen ) ”
  &&  (((( &( "p" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 i p_cur )
.

Definition longestPalindrom_partial_solve_wit_13 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((@Forall Z) AlnumCode str )) (PreH2 : ((string_length (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (1 <= r)) (PreH9 : (0 <= (i - r ))) (PreH10 : ((i + r ) <= len)) (PreH11 : (0 <= id)) (PreH12 : (id < i)) (PreH13 : (0 <= limit)) (PreH14 : (limit <= len)) (PreH15 : (0 <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : (0 <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = 0)) (PreH20 : (ret = 0)) (PreH21 : (0 <= mirror)) (PreH22 : (mirror < len)) (PreH23 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (store_string s str )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (1 <= r) ”
  &&  “ (0 <= (i - r )) ”
  &&  “ ((i + r ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < len) ”
  &&  “ (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen ) ”
  &&  (((( &( "s2" ) ) + ((i + r ) * sizeof(CHAR)))) # Char  |-> (Znth ((i + r ) - 0 ) s2_full 0))
  **  (CharArray.missing_i ( &( "s2" ) ) (i + r ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
.

Definition longestPalindrom_partial_solve_wit_14 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((@Forall Z) AlnumCode str )) (PreH2 : ((string_length (str)) = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= i)) (PreH7 : (i < len)) (PreH8 : (1 <= r)) (PreH9 : (0 <= (i - r ))) (PreH10 : ((i + r ) <= len)) (PreH11 : (0 <= id)) (PreH12 : (id < i)) (PreH13 : (0 <= limit)) (PreH14 : (limit <= len)) (PreH15 : (0 <= maxLen)) (PreH16 : (maxLen <= n)) (PreH17 : (0 <= maxId)) (PreH18 : (maxId < len)) (PreH19 : (j = 0)) (PreH20 : (ret = 0)) (PreH21 : (0 <= mirror)) (PreH22 : (mirror < len)) (PreH23 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (1 <= r) ”
  &&  “ (0 <= (i - r )) ”
  &&  “ ((i + r ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < len) ”
  &&  “ (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen ) ”
  &&  (((( &( "s2" ) ) + ((i - r ) * sizeof(CHAR)))) # Char  |-> (Znth ((i - r ) - 0 ) s2_full 0))
  **  (CharArray.missing_i ( &( "s2" ) ) (i - r ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
.

Definition longestPalindrom_partial_solve_wit_15 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_written: (@list Z)) (len: Z) (i: Z) (r: Z) (id: Z) (limit: Z) (maxLen: Z) (maxId: Z) (j: Z) (ret: Z) (mirror: Z)  (PreH1 : ((Znth ((i + r ) - 0 ) s2_full 0) = (Znth ((i - r ) - 0 ) s2_full 0))) (PreH2 : ((@Forall Z) AlnumCode str )) (PreH3 : ((string_length (str)) = n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 1000)) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (1 <= i)) (PreH8 : (i < len)) (PreH9 : (1 <= r)) (PreH10 : (0 <= (i - r ))) (PreH11 : ((i + r ) <= len)) (PreH12 : (0 <= id)) (PreH13 : (id < i)) (PreH14 : (0 <= limit)) (PreH15 : (limit <= len)) (PreH16 : (0 <= maxLen)) (PreH17 : (maxLen <= n)) (PreH18 : (0 <= maxId)) (PreH19 : (maxId < len)) (PreH20 : (j = 0)) (PreH21 : (ret = 0)) (PreH22 : (0 <= mirror)) (PreH23 : (mirror < len)) (PreH24 : (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 (i + 1 ) p_written )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
|--
  “ ((Znth ((i + r ) - 0 ) s2_full 0) = (Znth ((i - r ) - 0 ) s2_full 0)) ”
  &&  “ ((@Forall Z) AlnumCode str ) ”
  &&  “ ((string_length (str)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= i) ”
  &&  “ (i < len) ”
  &&  “ (1 <= r) ”
  &&  “ (0 <= (i - r )) ”
  &&  “ ((i + r ) <= len) ”
  &&  “ (0 <= id) ”
  &&  “ (id < i) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (0 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= maxId) ”
  &&  “ (maxId < len) ”
  &&  “ (j = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (0 <= mirror) ”
  &&  “ (mirror < len) ”
  &&  “ (ExpansionLoopState str s2_full len p_written i r id limit maxId maxLen ) ”
  &&  (((( &( "p" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "p" ) ) i 0 (i + 1 ) p_written )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.undef_full output (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.undef_seg ( &( "p" ) ) (i + 1 ) 2003 )
.

Definition longestPalindrom_partial_solve_wit_16 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (i <= (maxId + maxLen ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (len = ((2 * n ) + 2 ))) (PreH5 : (1 <= maxLen)) (PreH6 : (maxLen <= n)) (PreH7 : (0 <= (maxId - maxLen ))) (PreH8 : ((maxId + maxLen ) < len)) (PreH9 : ((maxId - maxLen ) <= i)) (PreH10 : (i <= ((maxId + maxLen ) + 1 ))) (PreH11 : (0 <= j)) (PreH12 : (j <= maxLen)) (PreH13 : (0 <= id)) (PreH14 : (id < len)) (PreH15 : (0 <= limit)) (PreH16 : (limit <= len)) (PreH17 : (r = 0)) (PreH18 : (mirror = 0)) (PreH19 : (ret = 0)) (PreH20 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH21 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (store_string s str )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ (i <= (maxId + maxLen )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= (maxId - maxLen )) ”
  &&  “ ((maxId + maxLen ) < len) ”
  &&  “ ((maxId - maxLen ) <= i) ”
  &&  “ (i <= ((maxId + maxLen ) + 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= maxLen) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j ) ”
  &&  “ (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen ) ”
  &&  (((( &( "s2" ) ) + (i * sizeof(CHAR)))) # Char  |-> (Znth (i - 0 ) s2_full 0))
  **  (CharArray.missing_i ( &( "s2" ) ) i 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
.

Definition longestPalindrom_partial_solve_wit_17 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ ((Znth (i - 0 ) s2_full 0) <> 35) ”
  &&  “ (i <= (maxId + maxLen )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= (maxId - maxLen )) ”
  &&  “ ((maxId + maxLen ) < len) ”
  &&  “ ((maxId - maxLen ) <= i) ”
  &&  “ (i <= ((maxId + maxLen ) + 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= maxLen) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j ) ”
  &&  “ (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen ) ”
  &&  (((( &( "s2" ) ) + (i * sizeof(CHAR)))) # Char  |-> (Znth (i - 0 ) s2_full 0))
  **  (CharArray.missing_i ( &( "s2" ) ) i 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
.

Definition longestPalindrom_partial_solve_wit_18 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (s2_full: (@list Z)) (p_done: (@list Z)) (out_prefix: (@list Z)) (len: Z) (maxLen: Z) (maxId: Z) (i: Z) (j: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : ((Znth (i - 0 ) s2_full 0) <> 35)) (PreH2 : (i <= (maxId + maxLen ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 1000)) (PreH5 : (len = ((2 * n ) + 2 ))) (PreH6 : (1 <= maxLen)) (PreH7 : (maxLen <= n)) (PreH8 : (0 <= (maxId - maxLen ))) (PreH9 : ((maxId + maxLen ) < len)) (PreH10 : ((maxId - maxLen ) <= i)) (PreH11 : (i <= ((maxId + maxLen ) + 1 ))) (PreH12 : (0 <= j)) (PreH13 : (j <= maxLen)) (PreH14 : (0 <= id)) (PreH15 : (id < len)) (PreH16 : (0 <= limit)) (PreH17 : (limit <= len)) (PreH18 : (r = 0)) (PreH19 : (mirror = 0)) (PreH20 : (ret = 0)) (PreH21 : (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j )) (PreH22 : (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen )),
  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
|--
  “ ((Znth (i - 0 ) s2_full 0) <> 35) ”
  &&  “ (i <= (maxId + maxLen )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (0 <= (maxId - maxLen )) ”
  &&  “ ((maxId + maxLen ) < len) ”
  &&  “ ((maxId - maxLen ) <= i) ”
  &&  “ (i <= ((maxId + maxLen ) + 1 )) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= maxLen) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (OutputCopyPrefix s2_full out_prefix (maxId - maxLen ) i j ) ”
  &&  “ (LongestPalindromeResult str (NonHashChars (((@sublist Z) ((maxId - maxLen )) (((maxId + maxLen ) + 1 )) (s2_full)))) maxLen ) ”
  &&  (((output + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.seg ( &( "s2" ) ) 0 (len + 1 ) s2_full )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg ( &( "s2" ) ) (len + 1 ) 2003 )
  **  (IntArray.seg ( &( "p" ) ) 0 len p_done )
  **  (IntArray.undef_seg ( &( "p" ) ) len 2003 )
.

Definition longestPalindrom_partial_solve_wit_19 :=
forall (str: (@list Z)) (s: Z) (n: Z) (output: Z) (out_prefix: (@list Z)) (j: Z) (maxLen: Z) (i: Z) (maxId: Z) (len: Z) (id: Z) (limit: Z) (r: Z) (mirror: Z) (ret: Z)  (PreH1 : (j = maxLen)) (PreH2 : (1 <= maxLen)) (PreH3 : (maxLen <= n)) (PreH4 : (n <= 1000)) (PreH5 : (i = ((maxId + maxLen ) + 1 ))) (PreH6 : (len = ((2 * n ) + 2 ))) (PreH7 : (0 <= id)) (PreH8 : (id < len)) (PreH9 : (0 <= limit)) (PreH10 : (limit <= len)) (PreH11 : (r = 0)) (PreH12 : (mirror = 0)) (PreH13 : (ret = 0)) (PreH14 : (LongestPalindromeResult str out_prefix maxLen )),
  (store_string s str )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_seg output j (n + 1 ) )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (IntArray.undef_full ( &( "p" ) ) 2003 )
|--
  “ (j = maxLen) ”
  &&  “ (1 <= maxLen) ”
  &&  “ (maxLen <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (i = ((maxId + maxLen ) + 1 )) ”
  &&  “ (len = ((2 * n ) + 2 )) ”
  &&  “ (0 <= id) ”
  &&  “ (id < len) ”
  &&  “ (0 <= limit) ”
  &&  “ (limit <= len) ”
  &&  “ (r = 0) ”
  &&  “ (mirror = 0) ”
  &&  “ (ret = 0) ”
  &&  “ (LongestPalindromeResult str out_prefix maxLen ) ”
  &&  (((output + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg output (j + 1 ) (n + 1 ) )
  **  (CharArray.full s ((string_length (str)) + 1 ) (c_string (str)) )
  **  (CharArray.full output j out_prefix )
  **  (CharArray.undef_full ( &( "s2" ) ) 2003 )
  **  (IntArray.undef_full ( &( "p" ) ) 2003 )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_longestPalindrom_safety_wit_1 : longestPalindrom_safety_wit_1.
Axiom proof_of_longestPalindrom_safety_wit_2 : longestPalindrom_safety_wit_2.
Axiom proof_of_longestPalindrom_safety_wit_3 : longestPalindrom_safety_wit_3.
Axiom proof_of_longestPalindrom_safety_wit_4 : longestPalindrom_safety_wit_4.
Axiom proof_of_longestPalindrom_safety_wit_5 : longestPalindrom_safety_wit_5.
Axiom proof_of_longestPalindrom_safety_wit_6 : longestPalindrom_safety_wit_6.
Axiom proof_of_longestPalindrom_safety_wit_7 : longestPalindrom_safety_wit_7.
Axiom proof_of_longestPalindrom_safety_wit_8 : longestPalindrom_safety_wit_8.
Axiom proof_of_longestPalindrom_safety_wit_9 : longestPalindrom_safety_wit_9.
Axiom proof_of_longestPalindrom_safety_wit_10 : longestPalindrom_safety_wit_10.
Axiom proof_of_longestPalindrom_safety_wit_11 : longestPalindrom_safety_wit_11.
Axiom proof_of_longestPalindrom_safety_wit_12 : longestPalindrom_safety_wit_12.
Axiom proof_of_longestPalindrom_safety_wit_13 : longestPalindrom_safety_wit_13.
Axiom proof_of_longestPalindrom_safety_wit_14 : longestPalindrom_safety_wit_14.
Axiom proof_of_longestPalindrom_safety_wit_15 : longestPalindrom_safety_wit_15.
Axiom proof_of_longestPalindrom_safety_wit_16 : longestPalindrom_safety_wit_16.
Axiom proof_of_longestPalindrom_safety_wit_17 : longestPalindrom_safety_wit_17.
Axiom proof_of_longestPalindrom_safety_wit_18 : longestPalindrom_safety_wit_18.
Axiom proof_of_longestPalindrom_safety_wit_19 : longestPalindrom_safety_wit_19.
Axiom proof_of_longestPalindrom_safety_wit_20 : longestPalindrom_safety_wit_20.
Axiom proof_of_longestPalindrom_safety_wit_21 : longestPalindrom_safety_wit_21.
Axiom proof_of_longestPalindrom_safety_wit_22 : longestPalindrom_safety_wit_22.
Axiom proof_of_longestPalindrom_safety_wit_23 : longestPalindrom_safety_wit_23.
Axiom proof_of_longestPalindrom_safety_wit_24 : longestPalindrom_safety_wit_24.
Axiom proof_of_longestPalindrom_safety_wit_25 : longestPalindrom_safety_wit_25.
Axiom proof_of_longestPalindrom_safety_wit_26 : longestPalindrom_safety_wit_26.
Axiom proof_of_longestPalindrom_safety_wit_27 : longestPalindrom_safety_wit_27.
Axiom proof_of_longestPalindrom_safety_wit_28 : longestPalindrom_safety_wit_28.
Axiom proof_of_longestPalindrom_safety_wit_29 : longestPalindrom_safety_wit_29.
Axiom proof_of_longestPalindrom_safety_wit_30 : longestPalindrom_safety_wit_30.
Axiom proof_of_longestPalindrom_safety_wit_31 : longestPalindrom_safety_wit_31.
Axiom proof_of_longestPalindrom_safety_wit_32 : longestPalindrom_safety_wit_32.
Axiom proof_of_longestPalindrom_safety_wit_33 : longestPalindrom_safety_wit_33.
Axiom proof_of_longestPalindrom_safety_wit_34 : longestPalindrom_safety_wit_34.
Axiom proof_of_longestPalindrom_safety_wit_35 : longestPalindrom_safety_wit_35.
Axiom proof_of_longestPalindrom_safety_wit_36 : longestPalindrom_safety_wit_36.
Axiom proof_of_longestPalindrom_safety_wit_37 : longestPalindrom_safety_wit_37.
Axiom proof_of_longestPalindrom_safety_wit_38 : longestPalindrom_safety_wit_38.
Axiom proof_of_longestPalindrom_safety_wit_39 : longestPalindrom_safety_wit_39.
Axiom proof_of_longestPalindrom_safety_wit_40 : longestPalindrom_safety_wit_40.
Axiom proof_of_longestPalindrom_safety_wit_41 : longestPalindrom_safety_wit_41.
Axiom proof_of_longestPalindrom_safety_wit_42 : longestPalindrom_safety_wit_42.
Axiom proof_of_longestPalindrom_safety_wit_43 : longestPalindrom_safety_wit_43.
Axiom proof_of_longestPalindrom_safety_wit_44 : longestPalindrom_safety_wit_44.
Axiom proof_of_longestPalindrom_safety_wit_45 : longestPalindrom_safety_wit_45.
Axiom proof_of_longestPalindrom_safety_wit_46 : longestPalindrom_safety_wit_46.
Axiom proof_of_longestPalindrom_safety_wit_47 : longestPalindrom_safety_wit_47.
Axiom proof_of_longestPalindrom_safety_wit_48 : longestPalindrom_safety_wit_48.
Axiom proof_of_longestPalindrom_safety_wit_49 : longestPalindrom_safety_wit_49.
Axiom proof_of_longestPalindrom_safety_wit_50 : longestPalindrom_safety_wit_50.
Axiom proof_of_longestPalindrom_safety_wit_51 : longestPalindrom_safety_wit_51.
Axiom proof_of_longestPalindrom_safety_wit_52 : longestPalindrom_safety_wit_52.
Axiom proof_of_longestPalindrom_safety_wit_53 : longestPalindrom_safety_wit_53.
Axiom proof_of_longestPalindrom_safety_wit_54 : longestPalindrom_safety_wit_54.
Axiom proof_of_longestPalindrom_safety_wit_55 : longestPalindrom_safety_wit_55.
Axiom proof_of_longestPalindrom_safety_wit_56 : longestPalindrom_safety_wit_56.
Axiom proof_of_longestPalindrom_safety_wit_57 : longestPalindrom_safety_wit_57.
Axiom proof_of_longestPalindrom_safety_wit_58 : longestPalindrom_safety_wit_58.
Axiom proof_of_longestPalindrom_safety_wit_59 : longestPalindrom_safety_wit_59.
Axiom proof_of_longestPalindrom_safety_wit_60 : longestPalindrom_safety_wit_60.
Axiom proof_of_longestPalindrom_safety_wit_61 : longestPalindrom_safety_wit_61.
Axiom proof_of_longestPalindrom_safety_wit_62 : longestPalindrom_safety_wit_62.
Axiom proof_of_longestPalindrom_safety_wit_63 : longestPalindrom_safety_wit_63.
Axiom proof_of_longestPalindrom_safety_wit_64 : longestPalindrom_safety_wit_64.
Axiom proof_of_longestPalindrom_safety_wit_65 : longestPalindrom_safety_wit_65.
Axiom proof_of_longestPalindrom_safety_wit_66 : longestPalindrom_safety_wit_66.
Axiom proof_of_longestPalindrom_safety_wit_67 : longestPalindrom_safety_wit_67.
Axiom proof_of_longestPalindrom_safety_wit_68 : longestPalindrom_safety_wit_68.
Axiom proof_of_longestPalindrom_safety_wit_69 : longestPalindrom_safety_wit_69.
Axiom proof_of_longestPalindrom_safety_wit_70 : longestPalindrom_safety_wit_70.
Axiom proof_of_longestPalindrom_safety_wit_71 : longestPalindrom_safety_wit_71.
Axiom proof_of_longestPalindrom_safety_wit_72 : longestPalindrom_safety_wit_72.
Axiom proof_of_longestPalindrom_safety_wit_73 : longestPalindrom_safety_wit_73.
Axiom proof_of_longestPalindrom_safety_wit_74 : longestPalindrom_safety_wit_74.
Axiom proof_of_longestPalindrom_safety_wit_75 : longestPalindrom_safety_wit_75.
Axiom proof_of_longestPalindrom_safety_wit_76 : longestPalindrom_safety_wit_76.
Axiom proof_of_longestPalindrom_safety_wit_77 : longestPalindrom_safety_wit_77.
Axiom proof_of_longestPalindrom_safety_wit_78 : longestPalindrom_safety_wit_78.
Axiom proof_of_longestPalindrom_safety_wit_79 : longestPalindrom_safety_wit_79.
Axiom proof_of_longestPalindrom_safety_wit_80 : longestPalindrom_safety_wit_80.
Axiom proof_of_longestPalindrom_safety_wit_81 : longestPalindrom_safety_wit_81.
Axiom proof_of_longestPalindrom_safety_wit_82 : longestPalindrom_safety_wit_82.
Axiom proof_of_longestPalindrom_safety_wit_83 : longestPalindrom_safety_wit_83.
Axiom proof_of_longestPalindrom_entail_wit_1 : longestPalindrom_entail_wit_1.
Axiom proof_of_longestPalindrom_entail_wit_2 : longestPalindrom_entail_wit_2.
Axiom proof_of_longestPalindrom_entail_wit_3 : longestPalindrom_entail_wit_3.
Axiom proof_of_longestPalindrom_entail_wit_4 : longestPalindrom_entail_wit_4.
Axiom proof_of_longestPalindrom_entail_wit_5_1 : longestPalindrom_entail_wit_5_1.
Axiom proof_of_longestPalindrom_entail_wit_5_2 : longestPalindrom_entail_wit_5_2.
Axiom proof_of_longestPalindrom_entail_wit_5_3 : longestPalindrom_entail_wit_5_3.
Axiom proof_of_longestPalindrom_entail_wit_6 : longestPalindrom_entail_wit_6.
Axiom proof_of_longestPalindrom_entail_wit_7_1 : longestPalindrom_entail_wit_7_1.
Axiom proof_of_longestPalindrom_entail_wit_7_2 : longestPalindrom_entail_wit_7_2.
Axiom proof_of_longestPalindrom_entail_wit_7_3 : longestPalindrom_entail_wit_7_3.
Axiom proof_of_longestPalindrom_entail_wit_7_4 : longestPalindrom_entail_wit_7_4.
Axiom proof_of_longestPalindrom_entail_wit_8 : longestPalindrom_entail_wit_8.
Axiom proof_of_longestPalindrom_entail_wit_9_1 : longestPalindrom_entail_wit_9_1.
Axiom proof_of_longestPalindrom_entail_wit_9_2 : longestPalindrom_entail_wit_9_2.
Axiom proof_of_longestPalindrom_entail_wit_10 : longestPalindrom_entail_wit_10.
Axiom proof_of_longestPalindrom_return_wit_1 : longestPalindrom_return_wit_1.
Axiom proof_of_longestPalindrom_partial_solve_wit_1 : longestPalindrom_partial_solve_wit_1.
Axiom proof_of_longestPalindrom_partial_solve_wit_2 : longestPalindrom_partial_solve_wit_2.
Axiom proof_of_longestPalindrom_partial_solve_wit_3 : longestPalindrom_partial_solve_wit_3.
Axiom proof_of_longestPalindrom_partial_solve_wit_4 : longestPalindrom_partial_solve_wit_4.
Axiom proof_of_longestPalindrom_partial_solve_wit_5 : longestPalindrom_partial_solve_wit_5.
Axiom proof_of_longestPalindrom_partial_solve_wit_6 : longestPalindrom_partial_solve_wit_6.
Axiom proof_of_longestPalindrom_partial_solve_wit_7 : longestPalindrom_partial_solve_wit_7.
Axiom proof_of_longestPalindrom_partial_solve_wit_8 : longestPalindrom_partial_solve_wit_8.
Axiom proof_of_longestPalindrom_partial_solve_wit_9 : longestPalindrom_partial_solve_wit_9.
Axiom proof_of_longestPalindrom_partial_solve_wit_10 : longestPalindrom_partial_solve_wit_10.
Axiom proof_of_longestPalindrom_partial_solve_wit_11 : longestPalindrom_partial_solve_wit_11.
Axiom proof_of_longestPalindrom_partial_solve_wit_12 : longestPalindrom_partial_solve_wit_12.
Axiom proof_of_longestPalindrom_partial_solve_wit_13 : longestPalindrom_partial_solve_wit_13.
Axiom proof_of_longestPalindrom_partial_solve_wit_14 : longestPalindrom_partial_solve_wit_14.
Axiom proof_of_longestPalindrom_partial_solve_wit_15 : longestPalindrom_partial_solve_wit_15.
Axiom proof_of_longestPalindrom_partial_solve_wit_16 : longestPalindrom_partial_solve_wit_16.
Axiom proof_of_longestPalindrom_partial_solve_wit_17 : longestPalindrom_partial_solve_wit_17.
Axiom proof_of_longestPalindrom_partial_solve_wit_18 : longestPalindrom_partial_solve_wit_18.
Axiom proof_of_longestPalindrom_partial_solve_wit_19 : longestPalindrom_partial_solve_wit_19.

End VC_Correct.
