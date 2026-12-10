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

(*----- Function memcpy -----*)

Definition memcpy_safety_wit_1 :=
forall (bytes: (@list Z)) (dest: Z) (src: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memcpy_safety_wit_2 :=
forall (bytes: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((Znth i bytes 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src n bytes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition memcpy_safety_wit_3 :=
forall (bytes: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((Znth i bytes 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src n bytes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memcpy_entail_wit_1 :=
(
forall (bytes: (@list Z)) (dest: Z) (src: Z) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)),
  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (CharArray.full dest 0 ((@sublist Z) (0) (0) (bytes)) )
  **  (CharArray.undef_seg dest 0 n )
  **  (CharArray.full src n bytes )
) \/
(
forall (bytes: (@list Z)) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (bytes)) = (@nil Z)) ”
  &&  emp
).

Definition memcpy_entail_wit_1_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z)  (PreH1 : (all_ascii bytes )) (PreH2 : (((@Zlength Z) (bytes)) = n)) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)),
  (((@sublist Z) (0) (0) (bytes)) = (@nil Z))
.

Definition memcpy_entail_wit_2 :=
(
forall (bytes: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((Znth i bytes 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src n bytes )
|--
  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  (CharArray.full dest (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (bytes)) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src n bytes )
) \/
(
forall (bytes: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((Znth i bytes 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (bytes))) ”
  &&  emp
).

Definition memcpy_entail_wit_2_split_goal_1 :=
forall (bytes: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((Znth i bytes 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (bytes)))
.

Definition memcpy_return_wit_1 :=
(
forall (bytes: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full dest i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest i n )
  **  (CharArray.full src n bytes )
|--
  “ (dest = dest) ”
  &&  (CharArray.full dest n bytes )
  **  (CharArray.full src n bytes )
) \/
(
forall (bytes: (@list Z)) (dest: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full dest i ((@sublist Z) (0) (i) (bytes)) )
|--
  (CharArray.full dest n bytes )
).

Definition memcpy_return_wit_1_split_goal_spatial :=
forall (bytes: (@list Z)) (dest: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full dest i ((@sublist Z) (0) (i) (bytes)) )
|--
  (CharArray.full dest n bytes )
.

Definition memcpy_partial_solve_wit_1 :=
forall (bytes: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full dest i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest i n )
  **  (CharArray.full src n bytes )
|--
  “ (i < n) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((src + (i * sizeof(CHAR)))) # Char  |-> (Znth i bytes 0))
  **  (CharArray.missing_i src i 0 n bytes )
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest i n )
.

Definition memcpy_partial_solve_wit_2 :=
forall (bytes: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (all_ascii bytes )) (PreH3 : (((@Zlength Z) (bytes)) = n)) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full src n bytes )
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest i n )
|--
  “ (i < n) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src n bytes )
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (bytes)) )
.

(*----- Function memmove -----*)

Definition memmove_safety_wit_1 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : (all_ascii memory )) (PreH9 : (0 <= source)) (PreH10 : (0 <= destination)) (PreH11 : ((source + n ) <= ((@Zlength Z) (memory)))) (PreH12 : ((destination + n ) <= ((@Zlength Z) (memory)))) (PreH13 : (src = (base + source ))) (PreH14 : (dest = (base + destination ))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full base ((@Zlength Z) (memory)) memory )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memmove_safety_wit_2 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memmove_safety_wit_3 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) ((@replace_Znth Z) ((i - (-destination) )) ((signed_last_nbits (value) (8))) ((memmove_content (memory) (source) (destination) (i)))) )
  **  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition memmove_safety_wit_4 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) ((@replace_Znth Z) ((i - (-destination) )) ((signed_last_nbits (value) (8))) ((memmove_content (memory) (source) (destination) (i)))) )
  **  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "value" ) )) # Int  |-> value)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memmove_safety_wit_5 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (CharArray.full dest0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((signed_last_nbits (value) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg dest0 (i + 1 ) n0 )
  **  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (CharArray.full src0 n0 bytes )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition memmove_safety_wit_6 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (CharArray.full dest0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((signed_last_nbits (value) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg dest0 (i + 1 ) n0 )
  **  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  (CharArray.full src0 n0 bytes )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memmove_safety_wit_7 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i <= n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))),
  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memmove_safety_wit_8 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i <= n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)),
  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg dest0 0 i )
  **  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memmove_safety_wit_9 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition memmove_safety_wit_10 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memmove_safety_wit_11 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg dest0 0 i )
  **  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition memmove_safety_wit_12 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg dest0 0 i )
  **  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memmove_entail_wit_1_1 :=
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : (all_ascii memory )) (PreH9 : (0 <= source)) (PreH10 : (0 <= destination)) (PreH11 : ((source + n ) <= ((@Zlength Z) (memory)))) (PreH12 : ((destination + n ) <= ((@Zlength Z) (memory)))) (PreH13 : (src = (base + source ))) (PreH14 : (dest = (base + destination ))),
  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full base ((@Zlength Z) (memory)) memory )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= destination) ”
  &&  “ (destination < source) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (0)) )
) \/
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : (all_ascii memory )) (PreH9 : (0 <= source)) (PreH10 : (0 <= destination)) (PreH11 : ((source + n ) <= ((@Zlength Z) (memory)))) (PreH12 : ((destination + n ) <= ((@Zlength Z) (memory)))) (PreH13 : (src = (base + source ))) (PreH14 : (dest = (base + destination ))),
  (CharArray.full base ((@Zlength Z) (memory)) memory )
|--
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (0)) )
).

Definition memmove_entail_wit_1_1_split_goal_spatial :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : (all_ascii memory )) (PreH9 : (0 <= source)) (PreH10 : (0 <= destination)) (PreH11 : ((source + n ) <= ((@Zlength Z) (memory)))) (PreH12 : ((destination + n ) <= ((@Zlength Z) (memory)))) (PreH13 : (src = (base + source ))) (PreH14 : (dest = (base + destination ))),
  (CharArray.full base ((@Zlength Z) (memory)) memory )
|--
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (0)) )
.

Definition memmove_entail_wit_1_2 :=
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  (CharArray.full dest0 0 ((@sublist Z) (0) (0) (bytes)) )
  **  (CharArray.undef_seg dest0 0 n0 )
  **  (CharArray.full src0 n0 bytes )
) \/
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (((@sublist Z) (0) (0) (bytes)) = (@nil Z)) ”
  &&  (CharArray.undef_seg dest0 0 n0 )
  **  (CharArray.full src0 n0 bytes )
).

Definition memmove_entail_wit_1_2_split_goal_1 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (((@sublist Z) (0) (0) (bytes)) = (@nil Z)) ”
.

Definition memmove_entail_wit_1_2_split_goal_spatial :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest < src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  (CharArray.undef_seg dest0 0 n0 )
  **  (CharArray.full src0 n0 bytes )
.

Definition memmove_entail_wit_2_1 :=
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i < n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= destination) ”
  &&  “ (destination < source) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  “ ((Znth (i - (-source) ) (memmove_content (memory) (source) (destination) (i)) 0) = ((@Znth Z) ((source + i )) (memory) (0))) ”
  &&  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) (source) (destination) (i)) )
) \/
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i < n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
|--
  “ ((Znth (i - (-source) ) (memmove_content (memory) (source) (destination) (i)) 0) = ((@Znth Z) ((source + i )) (memory) (0))) ”
  &&  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) (source) (destination) (i)) )
).

Definition memmove_entail_wit_2_1_split_goal_1 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i < n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
|--
  “ ((Znth (i - (-source) ) (memmove_content (memory) (source) (destination) (i)) 0) = ((@Znth Z) ((source + i )) (memory) (0))) ”
.

Definition memmove_entail_wit_2_1_split_goal_spatial :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i < n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
|--
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) (source) (destination) (i)) )
.

Definition memmove_entail_wit_2_2 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i < n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full src0 n0 bytes )
  **  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest0 i n0 )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  “ ((Znth i bytes 0) = ((@Znth Z) (i) (bytes) (0))) ”
  &&  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest0 i n0 )
  **  (CharArray.full src0 n0 bytes )
.

Definition memmove_entail_wit_3_1 :=
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) ((@replace_Znth Z) ((i - (-destination) )) ((signed_last_nbits (value) (8))) ((memmove_content (memory) (source) (destination) (i)))) )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= destination) ”
  &&  “ (destination < source) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) ((i + 1 ))) )
) \/
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) ((@replace_Znth Z) ((i - (-destination) )) ((signed_last_nbits (value) (8))) ((memmove_content (memory) (source) (destination) (i)))) )
|--
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) ((i + 1 ))) )
).

Definition memmove_entail_wit_3_1_split_goal_spatial :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) ((@replace_Znth Z) ((i - (-destination) )) ((signed_last_nbits (value) (8))) ((memmove_content (memory) (source) (destination) (i)))) )
|--
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) ((i + 1 ))) )
.

Definition memmove_entail_wit_3_2 :=
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (CharArray.full dest0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((signed_last_nbits (value) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg dest0 (i + 1 ) n0 )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  (CharArray.full dest0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (bytes)) )
  **  (CharArray.undef_seg dest0 (i + 1 ) n0 )
  **  (CharArray.full src0 n0 bytes )
) \/
(
forall (bytes: (@list Z)) (mode: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((signed_last_nbits (value) (8))) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (bytes))) ”
  &&  emp
).

Definition memmove_entail_wit_3_2_split_goal_1 :=
forall (bytes: (@list Z)) (mode: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (((@app Z) (((@sublist Z) (0) (i) (bytes))) (((@cons Z) ((signed_last_nbits (value) (8))) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (bytes)))
.

Definition memmove_entail_wit_4_1 :=
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : (all_ascii memory )) (PreH9 : (0 <= source)) (PreH10 : (0 <= destination)) (PreH11 : ((source + n ) <= ((@Zlength Z) (memory)))) (PreH12 : ((destination + n ) <= ((@Zlength Z) (memory)))) (PreH13 : (src = (base + source ))) (PreH14 : (dest = (base + destination ))),
  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full base ((@Zlength Z) (memory)) memory )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= destination) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + n )) ((destination + n )) ((n0 - n ))) )
) \/
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : (all_ascii memory )) (PreH9 : (0 <= source)) (PreH10 : (0 <= destination)) (PreH11 : ((source + n ) <= ((@Zlength Z) (memory)))) (PreH12 : ((destination + n ) <= ((@Zlength Z) (memory)))) (PreH13 : (src = (base + source ))) (PreH14 : (dest = (base + destination ))),
  (CharArray.full base ((@Zlength Z) (memory)) memory )
|--
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + n )) ((destination + n )) ((n0 - n ))) )
).

Definition memmove_entail_wit_4_1_split_goal_spatial :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 1)) (PreH8 : (all_ascii memory )) (PreH9 : (0 <= source)) (PreH10 : (0 <= destination)) (PreH11 : ((source + n ) <= ((@Zlength Z) (memory)))) (PreH12 : ((destination + n ) <= ((@Zlength Z) (memory)))) (PreH13 : (src = (base + source ))) (PreH14 : (dest = (base + destination ))),
  (CharArray.full base ((@Zlength Z) (memory)) memory )
|--
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + n )) ((destination + n )) ((n0 - n ))) )
.

Definition memmove_entail_wit_4_2 :=
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  ((( &( "dest" ) )) # Ptr  |-> dest0)
  **  ((( &( "src" ) )) # Ptr  |-> src0)
  **  ((( &( "n" ) )) # Int  |-> n0)
  **  (CharArray.undef_seg dest0 0 n )
  **  (CharArray.full (dest0 + (n * sizeof(CHAR))) (n0 - n ) ((@sublist Z) (n) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
) \/
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (((@sublist Z) (n0) (n0) (bytes)) = (@nil Z)) ”
  &&  (CharArray.undef_seg dest0 0 n )
  **  (CharArray.full src0 n0 bytes )
).

Definition memmove_entail_wit_4_2_split_goal_1 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  “ (((@sublist Z) (n0) (n0) (bytes)) = (@nil Z)) ”
.

Definition memmove_entail_wit_4_2_split_goal_spatial :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (dest: Z) (src: Z) (n: Z)  (PreH1 : (dest >= src)) (PreH2 : (dest = dest0)) (PreH3 : (src = src0)) (PreH4 : (n = n0)) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (mode = 0)) (PreH8 : (all_ascii bytes )) (PreH9 : (((@Zlength Z) (bytes)) = n)),
  (CharArray.undef_full dest n )
  **  (CharArray.full src n bytes )
|--
  (CharArray.undef_seg dest0 0 n )
  **  (CharArray.full src0 n0 bytes )
.

Definition memmove_entail_wit_5_1 :=
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= destination) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  “ ((Znth ((i - 1 ) - (-source) ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) 0) = ((@Znth Z) ((source + (i - 1 ) )) (memory) (0))) ”
  &&  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) ((source + ((i - 1 ) + 1 ) )) ((destination + ((i - 1 ) + 1 ) )) ((n0 - ((i - 1 ) + 1 ) ))) )
) \/
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  “ ((Znth ((i - 1 ) - (-source) ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) 0) = ((@Znth Z) ((source + (i - 1 ) )) (memory) (0))) ”
  &&  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) ((source + ((i - 1 ) + 1 ) )) ((destination + ((i - 1 ) + 1 ) )) ((n0 - ((i - 1 ) + 1 ) ))) )
).

Definition memmove_entail_wit_5_1_split_goal_1 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  “ ((Znth ((i - 1 ) - (-source) ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) 0) = ((@Znth Z) ((source + (i - 1 ) )) (memory) (0))) ”
.

Definition memmove_entail_wit_5_1_split_goal_spatial :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) ((source + ((i - 1 ) + 1 ) )) ((destination + ((i - 1 ) + 1 ) )) ((n0 - ((i - 1 ) + 1 ) ))) )
.

Definition memmove_entail_wit_5_2 :=
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full src0 n0 bytes )
  **  (CharArray.undef_seg dest0 0 i )
  **  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= (i - 1 )) ”
  &&  “ ((i - 1 ) < n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  “ ((Znth (i - 1 ) bytes 0) = ((@Znth Z) ((i - 1 )) (bytes) (0))) ”
  &&  (CharArray.undef_seg dest0 0 ((i - 1 ) + 1 ) )
  **  (CharArray.full (dest0 + (((i - 1 ) + 1 ) * sizeof(CHAR))) (n0 - ((i - 1 ) + 1 ) ) ((@sublist Z) (((i - 1 ) + 1 )) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
) \/
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
|--
  (CharArray.full (dest0 + (((i - 1 ) + 1 ) * sizeof(CHAR))) (n0 - ((i - 1 ) + 1 ) ) ((@sublist Z) (((i - 1 ) + 1 )) (n0) (bytes)) )
).

Definition memmove_entail_wit_5_2_split_goal_spatial :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
|--
  (CharArray.full (dest0 + (((i - 1 ) + 1 ) * sizeof(CHAR))) (n0 - ((i - 1 ) + 1 ) ) ((@sublist Z) (((i - 1 ) + 1 )) (n0) (bytes)) )
.

Definition memmove_entail_wit_6_1 :=
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) ((@replace_Znth Z) ((i - (-destination) )) ((signed_last_nbits (value) (8))) ((memmove_content (memory) ((source + (i + 1 ) )) ((destination + (i + 1 ) )) ((n0 - (i + 1 ) ))))) )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= destination) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
) \/
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) ((@replace_Znth Z) ((i - (-destination) )) ((signed_last_nbits (value) (8))) ((memmove_content (memory) ((source + (i + 1 ) )) ((destination + (i + 1 ) )) ((n0 - (i + 1 ) ))))) )
|--
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
).

Definition memmove_entail_wit_6_1_split_goal_spatial :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) ((@replace_Znth Z) ((i - (-destination) )) ((signed_last_nbits (value) (8))) ((memmove_content (memory) ((source + (i + 1 ) )) ((destination + (i + 1 ) )) ((n0 - (i + 1 ) ))))) )
|--
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
.

Definition memmove_entail_wit_6_2 :=
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (CharArray.undef_seg dest0 0 i )
  **  (((dest0 + (i * sizeof(CHAR)))) # Char  |-> (signed_last_nbits (value) (8)))
  **  (CharArray.full (dest0 + ((i + 1 ) * sizeof(CHAR))) (n0 - (i + 1 ) ) ((@sublist Z) ((i + 1 )) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  (CharArray.undef_seg dest0 0 i )
  **  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
) \/
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (((dest0 + (i * sizeof(CHAR)))) # Char  |-> (signed_last_nbits (value) (8)))
  **  (CharArray.full (dest0 + ((i + 1 ) * sizeof(CHAR))) (n0 - (i + 1 ) ) ((@sublist Z) ((i + 1 )) (n0) (bytes)) )
|--
  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
).

Definition memmove_entail_wit_6_2_split_goal_spatial :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (((dest0 + (i * sizeof(CHAR)))) # Char  |-> (signed_last_nbits (value) (8)))
  **  (CharArray.full (dest0 + ((i + 1 ) * sizeof(CHAR))) (n0 - (i + 1 ) ) ((@sublist Z) ((i + 1 )) (n0) (bytes)) )
|--
  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
.

Definition memmove_return_wit_1 :=
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
|--
  “ (dest0 = dest0) ”
  &&  “ (mode = 1) ”
  &&  (CharArray.full base ((@Zlength Z) (memory)) (memmove_content (memory) (source) (destination) (n0)) )
) \/
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
|--
  (CharArray.full base ((@Zlength Z) (memory)) (memmove_content (memory) (source) (destination) (n0)) )
).

Definition memmove_return_wit_1_split_goal_spatial :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
|--
  (CharArray.full base ((@Zlength Z) (memory)) (memmove_content (memory) (source) (destination) (n0)) )
.

Definition memmove_return_wit_2 :=
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest0 i n0 )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (dest0 = dest0) ”
  &&  “ (mode = 0) ”
  &&  (CharArray.full dest0 n0 bytes )
  **  (CharArray.full src0 n0 bytes )
) \/
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (n0: Z) (i: Z)  (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
|--
  (CharArray.full dest0 n0 bytes )
).

Definition memmove_return_wit_2_split_goal_spatial :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (n0: Z) (i: Z)  (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
|--
  (CharArray.full dest0 n0 bytes )
.

Definition memmove_return_wit_3 :=
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i <= 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  “ (dest0 = dest0) ”
  &&  “ (mode = 1) ”
  &&  (CharArray.full base ((@Zlength Z) (memory)) (memmove_content (memory) (source) (destination) (n0)) )
) \/
(
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i <= 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  (CharArray.full base ((@Zlength Z) (memory)) (memmove_content (memory) (source) (destination) (n0)) )
).

Definition memmove_return_wit_3_split_goal_spatial :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i <= 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  (CharArray.full base ((@Zlength Z) (memory)) (memmove_content (memory) (source) (destination) (n0)) )
.

Definition memmove_return_wit_4 :=
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i <= 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.undef_seg dest0 0 i )
  **  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (dest0 = dest0) ”
  &&  “ (mode = 0) ”
  &&  (CharArray.full dest0 n0 bytes )
  **  (CharArray.full src0 n0 bytes )
) \/
(
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (n0: Z) (i: Z)  (PreH1 : (i <= 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
|--
  (CharArray.full dest0 n0 bytes )
).

Definition memmove_return_wit_4_split_goal_spatial :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (n0: Z) (i: Z)  (PreH1 : (i <= 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
|--
  (CharArray.full dest0 n0 bytes )
.

Definition memmove_partial_solve_wit_1 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i < n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= destination)) (PreH9 : (destination < source)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
|--
  “ (i < n0) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= destination) ”
  &&  “ (destination < source) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  (((src0 + (i * sizeof(CHAR)))) # Char  |-> (Znth (i - (-source) ) (memmove_content (memory) (source) (destination) (i)) 0))
  **  (CharArray.missing_i src0 i (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) (source) (destination) (i)) )
.

Definition memmove_partial_solve_wit_2 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i < n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest0 i n0 )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (i < n0) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  (((src0 + (i * sizeof(CHAR)))) # Char  |-> (Znth i bytes 0))
  **  (CharArray.missing_i src0 i 0 n0 bytes )
  **  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest0 i n0 )
.

Definition memmove_partial_solve_wit_3 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= destination)) (PreH8 : (destination < source)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) (source) (destination) (i)) )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= destination) ”
  &&  “ (destination < source) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  “ (value = ((@Znth Z) ((source + i )) (memory) (0))) ”
  &&  (((dest0 + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dest0 i (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) (source) (destination) (i)) )
.

Definition memmove_partial_solve_wit_4 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.undef_seg dest0 i n0 )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  “ (value = ((@Znth Z) (i) (bytes) (0))) ”
  &&  (((dest0 + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg dest0 (i + 1 ) n0 )
  **  (CharArray.full dest0 i ((@sublist Z) (0) (i) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
.

Definition memmove_partial_solve_wit_5 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 1)) (PreH7 : (all_ascii memory )) (PreH8 : (0 <= source)) (PreH9 : (source <= destination)) (PreH10 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH12 : (src0 = (base + source ))) (PreH13 : (dest0 = (base + destination ))),
  (CharArray.seg src0 (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
|--
  “ (i > 0) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= destination) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  (((src0 + ((i - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth ((i - 1 ) - (-source) ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) 0))
  **  (CharArray.missing_i src0 (i - 1 ) (-source) (((@Zlength Z) (memory)) - source ) (memmove_content (memory) ((source + i )) ((destination + i )) ((n0 - i ))) )
.

Definition memmove_partial_solve_wit_6 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z)  (PreH1 : (i > 0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= n0)) (PreH6 : (mode = 0)) (PreH7 : (all_ascii bytes )) (PreH8 : (((@Zlength Z) (bytes)) = n0)),
  (CharArray.undef_seg dest0 0 i )
  **  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (i > 0) ”
  &&  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  (((src0 + ((i - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (i - 1 ) bytes 0))
  **  (CharArray.missing_i src0 (i - 1 ) 0 n0 bytes )
  **  (CharArray.undef_seg dest0 0 i )
  **  (CharArray.full (dest0 + (i * sizeof(CHAR))) (n0 - i ) ((@sublist Z) (i) (n0) (bytes)) )
.

Definition memmove_partial_solve_wit_7 :=
forall (memory: (@list Z)) (base: Z) (source: Z) (destination: Z) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 1)) (PreH6 : (all_ascii memory )) (PreH7 : (0 <= source)) (PreH8 : (source <= destination)) (PreH9 : ((source + n0 ) <= ((@Zlength Z) (memory)))) (PreH10 : ((destination + n0 ) <= ((@Zlength Z) (memory)))) (PreH11 : (src0 = (base + source ))) (PreH12 : (dest0 = (base + destination ))) (PreH13 : (value = ((@Znth Z) ((source + i )) (memory) (0)))),
  (CharArray.seg dest0 (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) ((source + (i + 1 ) )) ((destination + (i + 1 ) )) ((n0 - (i + 1 ) ))) )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n0) ”
  &&  “ (mode = 1) ”
  &&  “ (all_ascii memory ) ”
  &&  “ (0 <= source) ”
  &&  “ (source <= destination) ”
  &&  “ ((source + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ ((destination + n0 ) <= ((@Zlength Z) (memory))) ”
  &&  “ (src0 = (base + source )) ”
  &&  “ (dest0 = (base + destination )) ”
  &&  “ (value = ((@Znth Z) ((source + i )) (memory) (0))) ”
  &&  (((dest0 + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i dest0 i (-destination) (((@Zlength Z) (memory)) - destination ) (memmove_content (memory) ((source + (i + 1 ) )) ((destination + (i + 1 ) )) ((n0 - (i + 1 ) ))) )
.

Definition memmove_partial_solve_wit_8 :=
forall (bytes: (@list Z)) (mode: Z) (dest0: Z) (src0: Z) (n0: Z) (i: Z) (value: Z)  (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i < n0)) (PreH5 : (mode = 0)) (PreH6 : (all_ascii bytes )) (PreH7 : (((@Zlength Z) (bytes)) = n0)) (PreH8 : (value = ((@Znth Z) (i) (bytes) (0)))),
  (CharArray.undef_seg dest0 0 (i + 1 ) )
  **  (CharArray.full (dest0 + ((i + 1 ) * sizeof(CHAR))) (n0 - (i + 1 ) ) ((@sublist Z) ((i + 1 )) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
|--
  “ (0 <= n0) ”
  &&  “ (n0 < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n0) ”
  &&  “ (mode = 0) ”
  &&  “ (all_ascii bytes ) ”
  &&  “ (((@Zlength Z) (bytes)) = n0) ”
  &&  “ (value = ((@Znth Z) (i) (bytes) (0))) ”
  &&  (((dest0 + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i dest0 i 0 (i + 1 ) )
  **  (CharArray.full (dest0 + ((i + 1 ) * sizeof(CHAR))) (n0 - (i + 1 ) ) ((@sublist Z) ((i + 1 )) (n0) (bytes)) )
  **  (CharArray.full src0 n0 bytes )
.

(*----- Function memset -----*)

Definition memset_safety_wit_1 :=
forall (s: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_full s n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition memset_safety_wit_2 :=
forall (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full s (i + 1 ) ((@app Z) (((@repeat_Z Z) (c) (i))) (((@cons Z) (c) ((@nil Z))))) )
  **  (CharArray.undef_seg s (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition memset_safety_wit_3 :=
forall (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full s (i + 1 ) ((@app Z) (((@repeat_Z Z) (c) (i))) (((@cons Z) (c) ((@nil Z))))) )
  **  (CharArray.undef_seg s (i + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition memset_entail_wit_1 :=
(
forall (s: Z) (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)),
  (CharArray.undef_full s n )
|--
  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (CharArray.full s 0 ((@repeat_Z Z) (c) (0)) )
  **  (CharArray.undef_seg s 0 n )
) \/
(
forall (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)),
  TT && emp 
|--
  “ (((@repeat_Z Z) (c) (0)) = (@nil Z)) ”
  &&  emp
).

Definition memset_entail_wit_1_split_goal_1 :=
forall (c: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (0 <= c)) (PreH4 : (c <= 127)),
  (((@repeat_Z Z) (c) (0)) = (@nil Z))
.

Definition memset_entail_wit_2 :=
(
forall (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full s (i + 1 ) ((@app Z) (((@repeat_Z Z) (c) (i))) (((@cons Z) (c) ((@nil Z))))) )
  **  (CharArray.undef_seg s (i + 1 ) n )
|--
  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  (CharArray.full s (i + 1 ) ((@repeat_Z Z) (c) ((i + 1 ))) )
  **  (CharArray.undef_seg s (i + 1 ) n )
) \/
(
forall (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (c) (i))) (((@cons Z) (c) ((@nil Z))))) = ((@repeat_Z Z) (c) ((i + 1 )))) ”
  &&  emp
).

Definition memset_entail_wit_2_split_goal_1 :=
forall (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (((@app Z) (((@repeat_Z Z) (c) (i))) (((@cons Z) (c) ((@nil Z))))) = ((@repeat_Z Z) (c) ((i + 1 ))))
.

Definition memset_return_wit_1 :=
(
forall (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full s i ((@repeat_Z Z) (c) (i)) )
  **  (CharArray.undef_seg s i n )
|--
  “ (s = s) ”
  &&  (CharArray.full s n ((@repeat_Z Z) (c) (n)) )
) \/
(
forall (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full s i ((@repeat_Z Z) (c) (i)) )
|--
  (CharArray.full s n ((@repeat_Z Z) (c) (n)) )
).

Definition memset_return_wit_1_split_goal_spatial :=
forall (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full s i ((@repeat_Z Z) (c) (i)) )
|--
  (CharArray.full s n ((@repeat_Z Z) (c) (n)) )
.

Definition memset_partial_solve_wit_1 :=
forall (s: Z) (c: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 <= c)) (PreH5 : (c <= 127)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)),
  (CharArray.full s i ((@repeat_Z Z) (c) (i)) )
  **  (CharArray.undef_seg s i n )
|--
  “ (i < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 127) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg s (i + 1 ) n )
  **  (CharArray.full s i ((@repeat_Z Z) (c) (i)) )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_memcpy_safety_wit_1 : memcpy_safety_wit_1.
Axiom proof_of_memcpy_safety_wit_2 : memcpy_safety_wit_2.
Axiom proof_of_memcpy_safety_wit_3 : memcpy_safety_wit_3.
Axiom proof_of_memcpy_entail_wit_1 : memcpy_entail_wit_1.
Axiom proof_of_memcpy_entail_wit_2 : memcpy_entail_wit_2.
Axiom proof_of_memcpy_return_wit_1 : memcpy_return_wit_1.
Axiom proof_of_memcpy_partial_solve_wit_1 : memcpy_partial_solve_wit_1.
Axiom proof_of_memcpy_partial_solve_wit_2 : memcpy_partial_solve_wit_2.
Axiom proof_of_memmove_safety_wit_1 : memmove_safety_wit_1.
Axiom proof_of_memmove_safety_wit_2 : memmove_safety_wit_2.
Axiom proof_of_memmove_safety_wit_3 : memmove_safety_wit_3.
Axiom proof_of_memmove_safety_wit_4 : memmove_safety_wit_4.
Axiom proof_of_memmove_safety_wit_5 : memmove_safety_wit_5.
Axiom proof_of_memmove_safety_wit_6 : memmove_safety_wit_6.
Axiom proof_of_memmove_safety_wit_7 : memmove_safety_wit_7.
Axiom proof_of_memmove_safety_wit_8 : memmove_safety_wit_8.
Axiom proof_of_memmove_safety_wit_9 : memmove_safety_wit_9.
Axiom proof_of_memmove_safety_wit_10 : memmove_safety_wit_10.
Axiom proof_of_memmove_safety_wit_11 : memmove_safety_wit_11.
Axiom proof_of_memmove_safety_wit_12 : memmove_safety_wit_12.
Axiom proof_of_memmove_entail_wit_1_1 : memmove_entail_wit_1_1.
Axiom proof_of_memmove_entail_wit_1_2 : memmove_entail_wit_1_2.
Axiom proof_of_memmove_entail_wit_2_1 : memmove_entail_wit_2_1.
Axiom proof_of_memmove_entail_wit_2_2 : memmove_entail_wit_2_2.
Axiom proof_of_memmove_entail_wit_3_1 : memmove_entail_wit_3_1.
Axiom proof_of_memmove_entail_wit_3_2 : memmove_entail_wit_3_2.
Axiom proof_of_memmove_entail_wit_4_1 : memmove_entail_wit_4_1.
Axiom proof_of_memmove_entail_wit_4_2 : memmove_entail_wit_4_2.
Axiom proof_of_memmove_entail_wit_5_1 : memmove_entail_wit_5_1.
Axiom proof_of_memmove_entail_wit_5_2 : memmove_entail_wit_5_2.
Axiom proof_of_memmove_entail_wit_6_1 : memmove_entail_wit_6_1.
Axiom proof_of_memmove_entail_wit_6_2 : memmove_entail_wit_6_2.
Axiom proof_of_memmove_return_wit_1 : memmove_return_wit_1.
Axiom proof_of_memmove_return_wit_2 : memmove_return_wit_2.
Axiom proof_of_memmove_return_wit_3 : memmove_return_wit_3.
Axiom proof_of_memmove_return_wit_4 : memmove_return_wit_4.
Axiom proof_of_memmove_partial_solve_wit_1 : memmove_partial_solve_wit_1.
Axiom proof_of_memmove_partial_solve_wit_2 : memmove_partial_solve_wit_2.
Axiom proof_of_memmove_partial_solve_wit_3 : memmove_partial_solve_wit_3.
Axiom proof_of_memmove_partial_solve_wit_4 : memmove_partial_solve_wit_4.
Axiom proof_of_memmove_partial_solve_wit_5 : memmove_partial_solve_wit_5.
Axiom proof_of_memmove_partial_solve_wit_6 : memmove_partial_solve_wit_6.
Axiom proof_of_memmove_partial_solve_wit_7 : memmove_partial_solve_wit_7.
Axiom proof_of_memmove_partial_solve_wit_8 : memmove_partial_solve_wit_8.
Axiom proof_of_memset_safety_wit_1 : memset_safety_wit_1.
Axiom proof_of_memset_safety_wit_2 : memset_safety_wit_2.
Axiom proof_of_memset_safety_wit_3 : memset_safety_wit_3.
Axiom proof_of_memset_entail_wit_1 : memset_entail_wit_1.
Axiom proof_of_memset_entail_wit_2 : memset_entail_wit_2.
Axiom proof_of_memset_return_wit_1 : memset_return_wit_1.
Axiom proof_of_memset_partial_solve_wit_1 : memset_partial_solve_wit_1.

End VC_Correct.
