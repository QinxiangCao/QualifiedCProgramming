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

(*----- Function strcat -----*)

Definition strcat_safety_wit_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcat_safety_wit_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (dst_str)))) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcat_safety_wit_3 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition strcat_safety_wit_3_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition strcat_safety_wit_3_split_goal_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strcat_safety_wit_4 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strcat_safety_wit_5 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcat_safety_wit_6 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j <= (string_length (src_str)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcat_safety_wit_7 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((i + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + j )) ”
.

Definition strcat_safety_wit_8 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
).

Definition strcat_safety_wit_8_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  “ ((j + 1 ) <= INT_MAX) ”
.

Definition strcat_safety_wit_8_split_goal_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition strcat_safety_wit_9 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strcat_safety_wit_10 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  “ ((i + (j + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (j + 1 ) )) ”
.

Definition strcat_safety_wit_11 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcat_entail_wit_1 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)),
  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (string_length (dst_str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0)) ”
  &&  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z))  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0)) ”
  &&  “ (0 <= (string_length (dst_str))) ”
  &&  emp
).

Definition strcat_entail_wit_1_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z))  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))
.

Definition strcat_entail_wit_1_split_goal_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z))  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)),
  (0 <= (string_length (dst_str)))
.

Definition strcat_entail_wit_2 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (string_length (dst_str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (dst_str) (0)) <> 0)) ”
  &&  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (dst_str) (0)) <> 0)) ”
  &&  “ ((i + 1 ) <= (string_length (dst_str))) ”
  &&  emp
).

Definition strcat_entail_wit_2_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))
.

Definition strcat_entail_wit_2_split_goal_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((i + 1 ) <= (string_length (dst_str)))
.

Definition strcat_entail_wit_3 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (string_length (src_str))) ”
  &&  (CharArray.full dest ((string_length (dst_str)) + 0 ) ((@app Z) (dst_str) (((@sublist Z) (0) (0) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + 0 ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + 0 ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  “ (0 <= (string_length (src_str))) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 = (Znth ((string_length (dst_str)) + 0 ) (c_string (dst_str)) 0)) ”
  &&  (CharArray.full dest ((string_length (dst_str)) + 0 ) ((@app Z) (dst_str) (((@sublist Z) (0) (0) (src_str)))) )
).

Definition strcat_entail_wit_3_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  “ (0 <= (string_length (src_str))) ”
.

Definition strcat_entail_wit_3_split_goal_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  “ (i = (string_length (dst_str))) ”
.

Definition strcat_entail_wit_3_split_goal_3 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  “ (0 = (Znth ((string_length (dst_str)) + 0 ) (c_string (dst_str)) 0)) ”
.

Definition strcat_entail_wit_3_split_goal_spatial :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (dst_str)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  (CharArray.full dest ((string_length (dst_str)) + 0 ) ((@app Z) (dst_str) (((@sublist Z) (0) (0) (src_str)))) )
.

Definition strcat_entail_wit_4 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (i = (string_length (dst_str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (string_length (src_str))) ”
  &&  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (i = (string_length (dst_str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= (string_length (src_str)))),
  TT && emp 
|--
  “ (j < (string_length (src_str))) ”
  &&  emp
).

Definition strcat_entail_wit_4_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (i = (string_length (dst_str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= (string_length (src_str)))),
  (j < (string_length (src_str)))
.

Definition strcat_entail_wit_5 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= (string_length (src_str))) ”
  &&  (CharArray.full dest ((string_length (dst_str)) + (j + 1 ) ) ((@app Z) (dst_str) (((@sublist Z) (0) ((j + 1 )) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + (j + 1 ) ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + (j + 1 ) ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full dest ((string_length (dst_str)) + (j + 1 ) ) ((@app Z) (dst_str) (((@sublist Z) (0) ((j + 1 )) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + (j + 1 ) ) * sizeof(CHAR)))) # Char  |-> 0)
).

Definition strcat_entail_wit_5_split_goal_spatial :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full dest ((string_length (dst_str)) + (j + 1 ) ) ((@app Z) (dst_str) (((@sublist Z) (0) ((j + 1 )) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + (j + 1 ) ) * sizeof(CHAR)))) # Char  |-> 0)
.

Definition strcat_return_wit_1 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (i = (string_length (dst_str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (dest = dest) ”
  &&  (store_string dest ((@app Z) (dst_str) (src_str)) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (i = (string_length (dst_str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  (CharArray.full dest ((string_length (((@app Z) (dst_str) (src_str)))) + 1 ) (c_string (((@app Z) (dst_str) (src_str)))) )
).

Definition strcat_return_wit_1_split_goal_spatial :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH5 : (i = (string_length (dst_str)))) (PreH6 : (0 <= j)) (PreH7 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  (CharArray.full dest ((string_length (((@app Z) (dst_str) (src_str)))) + 1 ) (c_string (((@app Z) (dst_str) (src_str)))) )
.

Definition strcat_partial_solve_wit_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (string_length (src_str))) ”
  &&  (((dest + ((i + j ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
.

Definition strcat_partial_solve_wit_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z) (j: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX)) (PreH4 : (i = (string_length (dst_str)))) (PreH5 : (0 <= j)) (PreH6 : (j < (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < (string_length (src_str))) ”
  &&  (((dest + ((i + (j + 1 ) ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i dest (i + (j + 1 ) ) (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + (string_length (src_str)) ) + 1 ) )
  **  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
.

(*----- Function strncat -----*)

Definition strncat_safety_wit_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncat_safety_wit_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (dst_str)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncat_safety_wit_3 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strncat_safety_wit_4 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strncat_safety_wit_5 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncat_safety_wit_6 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (i = (string_length (dst_str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (j <= (string_length (src_str)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncat_safety_wit_7 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((i + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + j )) ”
.

Definition strncat_safety_wit_8 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition strncat_safety_wit_9 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strncat_safety_wit_10 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
|--
  “ ((i + (j + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (j + 1 ) )) ”
.

Definition strncat_safety_wit_11 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncat_entail_wit_1 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)),
  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (string_length (dst_str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0)) ”
  &&  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (n: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0)) ”
  &&  “ (0 <= (string_length (dst_str))) ”
  &&  emp
).

Definition strncat_entail_wit_1_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (n: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))
.

Definition strncat_entail_wit_1_split_goal_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (n: Z)  (PreH1 : (valid_string dst_str )) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)),
  (0 <= (string_length (dst_str)))
.

Definition strncat_entail_wit_2 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (string_length (dst_str))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (dst_str) (0)) <> 0)) ”
  &&  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (dst_str) (0)) <> 0)) ”
  &&  “ ((i + 1 ) <= (string_length (dst_str))) ”
  &&  emp
).

Definition strncat_entail_wit_2_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))
.

Definition strncat_entail_wit_2_split_goal_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) <> 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  ((i + 1 ) <= (string_length (dst_str)))
.

Definition strncat_entail_wit_3 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (store_string dest dst_str )
  **  (CharArray.undef_seg dest ((string_length (dst_str)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= (string_length (src_str))) ”
  &&  (CharArray.full dest ((string_length (dst_str)) + 0 ) ((@app Z) (dst_str) (((@sublist Z) (0) (0) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + 0 ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + 0 ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  “ (0 <= (string_length (src_str))) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 = (Znth ((string_length (dst_str)) + 0 ) (c_string (dst_str)) 0)) ”
  &&  (CharArray.full dest ((string_length (dst_str)) + 0 ) ((@app Z) (dst_str) (((@sublist Z) (0) (0) (src_str)))) )
).

Definition strncat_entail_wit_3_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  “ (0 <= (string_length (src_str))) ”
.

Definition strncat_entail_wit_3_split_goal_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  “ (i = (string_length (dst_str))) ”
.

Definition strncat_entail_wit_3_split_goal_3 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  “ (0 = (Znth ((string_length (dst_str)) + 0 ) (c_string (dst_str)) 0)) ”
.

Definition strncat_entail_wit_3_split_goal_spatial :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (dst_str)) 0) = 0)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (dst_str)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (dst_str) (0)) <> 0))),
  (CharArray.missing_i dest ((string_length (dst_str)) + 0 ) 0 ((string_length (dst_str)) + 1 ) (c_string (dst_str)) )
|--
  (CharArray.full dest ((string_length (dst_str)) + 0 ) ((@app Z) (dst_str) (((@sublist Z) (0) (0) (src_str)))) )
.

Definition strncat_entail_wit_4 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
|--
  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ ((j + 1 ) <= (string_length (src_str))) ”
  &&  (CharArray.full dest ((string_length (dst_str)) + (j + 1 ) ) ((@app Z) (dst_str) (((@sublist Z) (0) ((j + 1 )) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + (j + 1 ) ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + (j + 1 ) ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((j + 1 ) <= (string_length (src_str))) ”
  &&  (CharArray.full dest ((string_length (dst_str)) + (j + 1 ) ) ((@app Z) (dst_str) (((@sublist Z) (0) ((j + 1 )) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + (j + 1 ) ) * sizeof(CHAR)))) # Char  |-> 0)
).

Definition strncat_entail_wit_4_split_goal_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((j + 1 ) <= (string_length (src_str))) ”
.

Definition strncat_entail_wit_4_split_goal_spatial :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((((string_length (dst_str)) + j ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z)))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full dest ((string_length (dst_str)) + (j + 1 ) ) ((@app Z) (dst_str) (((@sublist Z) (0) ((j + 1 )) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + (j + 1 ) ) * sizeof(CHAR)))) # Char  |-> 0)
.

Definition strncat_return_wit_1 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (i = (string_length (dst_str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  EX (out: (@list Z)) ,
  “ (strncat_result dst_str src_str n out ) ”
  &&  “ (dest = dest) ”
  &&  (store_string dest out )
  **  (CharArray.undef_seg dest ((string_length (out)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (valid_string dst_str )) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH7 : (i = (string_length (dst_str)))) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
|--
  EX (out: (@list Z)) ,
  “ (strncat_result dst_str src_str n out ) ”
  &&  (CharArray.full dest ((string_length (out)) + 1 ) (c_string (out)) )
  **  (CharArray.undef_seg dest ((string_length (out)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
).

Definition strncat_return_wit_2 :=
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) = 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  EX (out: (@list Z)) ,
  “ (strncat_result dst_str src_str n out ) ”
  &&  “ (dest = dest) ”
  &&  (store_string dest out )
  **  (CharArray.undef_seg dest ((string_length (out)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) = 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
|--
  EX (out: (@list Z)) ,
  “ (strncat_result dst_str src_str n out ) ”
  &&  (CharArray.full dest ((string_length (out)) + 1 ) (c_string (out)) )
  **  (CharArray.undef_seg dest ((string_length (out)) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
).

Definition strncat_partial_solve_wit_1 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (((dest + (((string_length (dst_str)) + j ) * sizeof(CHAR)))) # Char  |-> 0)
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((Znth j (c_string (src_str)) 0) <> 0) ”
  &&  “ (j < n) ”
  &&  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (j <= (string_length (src_str))) ”
  &&  (((dest + ((i + j ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  (CharArray.full dest ((string_length (dst_str)) + j ) ((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str)))) )
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
.

Definition strncat_partial_solve_wit_2 :=
forall (dst_str: (@list Z)) (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j (c_string (src_str)) 0) <> 0)) (PreH2 : (j < n)) (PreH3 : (valid_string dst_str )) (PreH4 : (valid_string src_str )) (PreH5 : (0 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX)) (PreH8 : (i = (string_length (dst_str)))) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (j <= (string_length (src_str)))),
  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  (CharArray.undef_seg dest (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
|--
  “ ((Znth j (c_string (src_str)) 0) <> 0) ”
  &&  “ (j < n) ”
  &&  “ (valid_string dst_str ) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ ((((string_length (dst_str)) + n ) + 1 ) < INT_MAX) ”
  &&  “ (i = (string_length (dst_str))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (j <= (string_length (src_str))) ”
  &&  (((dest + ((i + (j + 1 ) ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i dest (i + (j + 1 ) ) (((string_length (dst_str)) + j ) + 1 ) (((string_length (dst_str)) + n ) + 1 ) )
  **  (CharArray.full dest (((string_length (dst_str)) + j ) + 1 ) ((@app Z) (((@app Z) (dst_str) (((@sublist Z) (0) (j) (src_str))))) (((@cons Z) ((Znth j (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_strcat_safety_wit_1 : strcat_safety_wit_1.
Axiom proof_of_strcat_safety_wit_2 : strcat_safety_wit_2.
Axiom proof_of_strcat_safety_wit_3 : strcat_safety_wit_3.
Axiom proof_of_strcat_safety_wit_4 : strcat_safety_wit_4.
Axiom proof_of_strcat_safety_wit_5 : strcat_safety_wit_5.
Axiom proof_of_strcat_safety_wit_6 : strcat_safety_wit_6.
Axiom proof_of_strcat_safety_wit_7 : strcat_safety_wit_7.
Axiom proof_of_strcat_safety_wit_8 : strcat_safety_wit_8.
Axiom proof_of_strcat_safety_wit_9 : strcat_safety_wit_9.
Axiom proof_of_strcat_safety_wit_10 : strcat_safety_wit_10.
Axiom proof_of_strcat_safety_wit_11 : strcat_safety_wit_11.
Axiom proof_of_strcat_entail_wit_1 : strcat_entail_wit_1.
Axiom proof_of_strcat_entail_wit_2 : strcat_entail_wit_2.
Axiom proof_of_strcat_entail_wit_3 : strcat_entail_wit_3.
Axiom proof_of_strcat_entail_wit_4 : strcat_entail_wit_4.
Axiom proof_of_strcat_entail_wit_5 : strcat_entail_wit_5.
Axiom proof_of_strcat_return_wit_1 : strcat_return_wit_1.
Axiom proof_of_strcat_partial_solve_wit_1 : strcat_partial_solve_wit_1.
Axiom proof_of_strcat_partial_solve_wit_2 : strcat_partial_solve_wit_2.
Axiom proof_of_strncat_safety_wit_1 : strncat_safety_wit_1.
Axiom proof_of_strncat_safety_wit_2 : strncat_safety_wit_2.
Axiom proof_of_strncat_safety_wit_3 : strncat_safety_wit_3.
Axiom proof_of_strncat_safety_wit_4 : strncat_safety_wit_4.
Axiom proof_of_strncat_safety_wit_5 : strncat_safety_wit_5.
Axiom proof_of_strncat_safety_wit_6 : strncat_safety_wit_6.
Axiom proof_of_strncat_safety_wit_7 : strncat_safety_wit_7.
Axiom proof_of_strncat_safety_wit_8 : strncat_safety_wit_8.
Axiom proof_of_strncat_safety_wit_9 : strncat_safety_wit_9.
Axiom proof_of_strncat_safety_wit_10 : strncat_safety_wit_10.
Axiom proof_of_strncat_safety_wit_11 : strncat_safety_wit_11.
Axiom proof_of_strncat_entail_wit_1 : strncat_entail_wit_1.
Axiom proof_of_strncat_entail_wit_2 : strncat_entail_wit_2.
Axiom proof_of_strncat_entail_wit_3 : strncat_entail_wit_3.
Axiom proof_of_strncat_entail_wit_4 : strncat_entail_wit_4.
Axiom proof_of_strncat_return_wit_1 : strncat_return_wit_1.
Axiom proof_of_strncat_return_wit_2 : strncat_return_wit_2.
Axiom proof_of_strncat_partial_solve_wit_1 : strncat_partial_solve_wit_1.
Axiom proof_of_strncat_partial_solve_wit_2 : strncat_partial_solve_wit_2.

End VC_Correct.
