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

(*----- Function strcpy -----*)

Definition strcpy_safety_wit_1 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z)  (PreH1 : (valid_string src_str )) (PreH2 : ((string_length (src_str)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.undef_full dest ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcpy_safety_wit_2 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : (valid_string src_str )) (PreH2 : ((string_length (src_str)) < INT_MAX)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (src_str)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
  **  (CharArray.undef_seg dest i ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcpy_safety_wit_3 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strcpy_safety_wit_4 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strcpy_safety_wit_5 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
  **  (CharArray.undef_seg dest i ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strcpy_entail_wit_1 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z)  (PreH1 : (valid_string src_str )) (PreH2 : ((string_length (src_str)) < INT_MAX)),
  (CharArray.undef_full dest ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )
|--
  “ (valid_string src_str ) ”
  &&  “ ((string_length (src_str)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (string_length (src_str))) ”
  &&  (CharArray.full dest 0 ((@sublist Z) (0) (0) (src_str)) )
  **  (CharArray.undef_seg dest 0 ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z))  (PreH1 : (valid_string src_str )) (PreH2 : ((string_length (src_str)) < INT_MAX)),
  TT && emp 
|--
  “ (0 <= (string_length (src_str))) ”
  &&  “ (((@sublist Z) (0) (0) (src_str)) = (@nil Z)) ”
  &&  emp
).

Definition strcpy_entail_wit_1_split_goal_1 :=
forall (src_str: (@list Z))  (PreH1 : (valid_string src_str )) (PreH2 : ((string_length (src_str)) < INT_MAX)),
  (0 <= (string_length (src_str)))
.

Definition strcpy_entail_wit_1_split_goal_2 :=
forall (src_str: (@list Z))  (PreH1 : (valid_string src_str )) (PreH2 : ((string_length (src_str)) < INT_MAX)),
  (((@sublist Z) (0) (0) (src_str)) = (@nil Z))
.

Definition strcpy_entail_wit_2 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
|--
  “ (valid_string src_str ) ”
  &&  “ ((string_length (src_str)) < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (string_length (src_str))) ”
  &&  (CharArray.full dest (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (src_str)) )
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  TT && emp 
|--
  “ ((i + 1 ) <= (string_length (src_str))) ”
  &&  “ (((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (src_str))) ”
  &&  emp
).

Definition strcpy_entail_wit_2_split_goal_1 :=
forall (src_str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  ((i + 1 ) <= (string_length (src_str)))
.

Definition strcpy_entail_wit_2_split_goal_2 :=
forall (src_str: (@list Z)) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (src_str)))
.

Definition strcpy_return_wit_1 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
|--
  “ (dest = dest) ”
  &&  (store_string dest src_str )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z)) (dest: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
|--
  (CharArray.full dest ((string_length (src_str)) + 1 ) (c_string (src_str)) )
).

Definition strcpy_return_wit_1_split_goal_spatial :=
forall (src_str: (@list Z)) (dest: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
|--
  (CharArray.full dest ((string_length (src_str)) + 1 ) (c_string (src_str)) )
.

Definition strcpy_partial_solve_wit_1 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
  **  (CharArray.undef_seg dest i ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((Znth i (c_string (src_str)) 0) <> 0) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((string_length (src_str)) < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (string_length (src_str))) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
.

Definition strcpy_partial_solve_wit_2 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (valid_string src_str )) (PreH3 : ((string_length (src_str)) < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (src_str)))),
  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
  **  (CharArray.undef_seg dest i ((string_length (src_str)) + 1 ) )
  **  (store_string src src_str )
|--
  “ ((Znth i (c_string (src_str)) 0) = 0) ”
  &&  “ (valid_string src_str ) ”
  &&  “ ((string_length (src_str)) < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (string_length (src_str))) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg dest (i + 1 ) ((string_length (src_str)) + 1 ) )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
.

(*----- Function strncpy -----*)

Definition strncpy_safety_wit_1 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z)  (PreH1 : (valid_string src_str )) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.undef_full dest n )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncpy_safety_wit_2 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= (string_length (src_str)))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncpy_safety_wit_3 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strncpy_safety_wit_4 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strncpy_safety_wit_5 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full dest i out )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strncpy_safety_wit_6 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  (CharArray.full dest (i + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition strncpy_safety_wit_7 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  (CharArray.full dest (i + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dest" ) )) # Ptr  |-> dest)
  **  ((( &( "src" ) )) # Ptr  |-> src)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strncpy_entail_wit_1 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z)  (PreH1 : (valid_string src_str )) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  (CharArray.undef_full dest n )
  **  (store_string src src_str )
|--
  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= (string_length (src_str))) ”
  &&  (CharArray.full dest 0 ((@sublist Z) (0) (0) (src_str)) )
  **  (CharArray.undef_seg dest 0 n )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z)) (n: Z)  (PreH1 : (valid_string src_str )) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  TT && emp 
|--
  “ (0 <= (string_length (src_str))) ”
  &&  “ (((@sublist Z) (0) (0) (src_str)) = (@nil Z)) ”
  &&  emp
).

Definition strncpy_entail_wit_1_split_goal_1 :=
forall (src_str: (@list Z)) (n: Z)  (PreH1 : (valid_string src_str )) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  (0 <= (string_length (src_str)))
.

Definition strncpy_entail_wit_1_split_goal_2 :=
forall (src_str: (@list Z)) (n: Z)  (PreH1 : (valid_string src_str )) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)),
  (((@sublist Z) (0) (0) (src_str)) = (@nil Z))
.

Definition strncpy_entail_wit_2 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  (CharArray.full dest (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
|--
  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((i + 1 ) <= (string_length (src_str))) ”
  &&  (CharArray.full dest (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (src_str)) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  TT && emp 
|--
  “ ((i + 1 ) <= (string_length (src_str))) ”
  &&  “ (((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (src_str))) ”
  &&  emp
).

Definition strncpy_entail_wit_2_split_goal_1 :=
forall (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  ((i + 1 ) <= (string_length (src_str)))
.

Definition strncpy_entail_wit_2_split_goal_2 :=
forall (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  (((@app Z) (((@sublist Z) (0) (i) (src_str))) (((@cons Z) ((Znth i (c_string (src_str)) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (src_str)))
.

Definition strncpy_entail_wit_3_1 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= (string_length (src_str)))),
  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
|--
  EX (out: (@list Z)) ,
  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (strncpy_content src_str i out ) ”
  &&  “ ((i < n) -> ((string_length (src_str)) <= i)) ”
  &&  (CharArray.full dest i out )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= (string_length (src_str)))),
  TT && emp 
|--
  “ (strncpy_content src_str i ((@sublist Z) (0) (i) (src_str)) ) ”
  &&  emp
).

Definition strncpy_entail_wit_3_1_split_goal_1 :=
forall (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (i <= (string_length (src_str)))),
  (strncpy_content src_str i ((@sublist Z) (0) (i) (src_str)) )
.

Definition strncpy_entail_wit_3_2 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
|--
  EX (out: (@list Z)) ,
  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (strncpy_content src_str i out ) ”
  &&  “ ((i < n) -> ((string_length (src_str)) <= i)) ”
  &&  (CharArray.full dest i out )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  TT && emp 
|--
  “ ((i < n) -> ((string_length (src_str)) <= i)) ”
  &&  “ (strncpy_content src_str i ((@sublist Z) (0) (i) (src_str)) ) ”
  &&  emp
).

Definition strncpy_entail_wit_3_2_split_goal_1 :=
forall (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  ((i < n) -> ((string_length (src_str)) <= i))
.

Definition strncpy_entail_wit_3_2_split_goal_2 :=
forall (src_str: (@list Z)) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) = 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  (strncpy_content src_str i ((@sublist Z) (0) (i) (src_str)) )
.

Definition strncpy_entail_wit_4 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  (CharArray.full dest (i + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
|--
  EX (out_2: (@list Z)) ,
  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (strncpy_content src_str (i + 1 ) out_2 ) ”
  &&  “ (((i + 1 ) < n) -> ((string_length (src_str)) <= (i + 1 ))) ”
  &&  (CharArray.full dest (i + 1 ) out_2 )
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z)) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  TT && emp 
|--
  “ (strncpy_content src_str (i + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) ) ”
  &&  emp
).

Definition strncpy_entail_wit_4_split_goal_1 :=
forall (src_str: (@list Z)) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  (strncpy_content src_str (i + 1 ) ((@app Z) (out) (((@cons Z) (0) ((@nil Z))))) )
.

Definition strncpy_return_wit_1 :=
(
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  (CharArray.full dest i out )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
|--
  EX (out_2: (@list Z)) ,
  “ (strncpy_content src_str n out_2 ) ”
  &&  “ (dest = dest) ”
  &&  (CharArray.full dest n out_2 )
  **  (store_string src src_str )
) \/
(
forall (src_str: (@list Z)) (dest: Z) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  (CharArray.full dest i out )
|--
  EX (out_2: (@list Z)) ,
  “ (strncpy_content src_str n out_2 ) ”
  &&  (CharArray.full dest n out_2 )
).

Definition strncpy_partial_solve_wit_1 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (i: Z)  (PreH1 : ((Znth i (c_string (src_str)) 0) <> 0)) (PreH2 : (i < n)) (PreH3 : (valid_string src_str )) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i <= (string_length (src_str)))),
  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
|--
  “ ((Znth i (c_string (src_str)) 0) <> 0) ”
  &&  “ (i < n) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i <= (string_length (src_str))) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  (CharArray.full dest i ((@sublist Z) (0) (i) (src_str)) )
.

Definition strncpy_partial_solve_wit_2 :=
forall (src_str: (@list Z)) (dest: Z) (src: Z) (n: Z) (out: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (valid_string src_str )) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (strncpy_content src_str i out )) (PreH8 : ((i < n) -> ((string_length (src_str)) <= i))),
  (CharArray.full dest i out )
  **  (CharArray.undef_seg dest i n )
  **  (store_string src src_str )
|--
  “ (i < n) ”
  &&  “ (valid_string src_str ) ”
  &&  “ (0 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (strncpy_content src_str i out ) ”
  &&  “ ((i < n) -> ((string_length (src_str)) <= i)) ”
  &&  (((dest + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg dest (i + 1 ) n )
  **  (CharArray.full src ((string_length (src_str)) + 1 ) (c_string (src_str)) )
  **  (CharArray.full dest i out )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_strcpy_safety_wit_1 : strcpy_safety_wit_1.
Axiom proof_of_strcpy_safety_wit_2 : strcpy_safety_wit_2.
Axiom proof_of_strcpy_safety_wit_3 : strcpy_safety_wit_3.
Axiom proof_of_strcpy_safety_wit_4 : strcpy_safety_wit_4.
Axiom proof_of_strcpy_safety_wit_5 : strcpy_safety_wit_5.
Axiom proof_of_strcpy_entail_wit_1 : strcpy_entail_wit_1.
Axiom proof_of_strcpy_entail_wit_2 : strcpy_entail_wit_2.
Axiom proof_of_strcpy_return_wit_1 : strcpy_return_wit_1.
Axiom proof_of_strcpy_partial_solve_wit_1 : strcpy_partial_solve_wit_1.
Axiom proof_of_strcpy_partial_solve_wit_2 : strcpy_partial_solve_wit_2.
Axiom proof_of_strncpy_safety_wit_1 : strncpy_safety_wit_1.
Axiom proof_of_strncpy_safety_wit_2 : strncpy_safety_wit_2.
Axiom proof_of_strncpy_safety_wit_3 : strncpy_safety_wit_3.
Axiom proof_of_strncpy_safety_wit_4 : strncpy_safety_wit_4.
Axiom proof_of_strncpy_safety_wit_5 : strncpy_safety_wit_5.
Axiom proof_of_strncpy_safety_wit_6 : strncpy_safety_wit_6.
Axiom proof_of_strncpy_safety_wit_7 : strncpy_safety_wit_7.
Axiom proof_of_strncpy_entail_wit_1 : strncpy_entail_wit_1.
Axiom proof_of_strncpy_entail_wit_2 : strncpy_entail_wit_2.
Axiom proof_of_strncpy_entail_wit_3_1 : strncpy_entail_wit_3_1.
Axiom proof_of_strncpy_entail_wit_3_2 : strncpy_entail_wit_3_2.
Axiom proof_of_strncpy_entail_wit_4 : strncpy_entail_wit_4.
Axiom proof_of_strncpy_return_wit_1 : strncpy_return_wit_1.
Axiom proof_of_strncpy_partial_solve_wit_1 : strncpy_partial_solve_wit_1.
Axiom proof_of_strncpy_partial_solve_wit_2 : strncpy_partial_solve_wit_2.

End VC_Correct.
