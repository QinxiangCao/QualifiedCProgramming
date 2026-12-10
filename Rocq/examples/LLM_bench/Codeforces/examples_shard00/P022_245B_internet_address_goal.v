From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P022_245B_internet_address_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], void)%ctype :=
  fun F =>
ALL (plain: (@list Z)),
HoareFun ([ * i8;  * i8], void)%ctype
  (fun '((_ as s), (_ as out)) =>
  (“ (1 <= ((@Zlength Z) (plain))) ”
  &&  “ (((@Zlength Z) (plain)) <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (plain)))) -> ((97 <= (Znth i plain 0)) /\ ((Znth i plain 0) <= 122))) ”
  &&  “ (Pre plain ) ”
  &&  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )))
  (fun '((_ as s), (_ as out)) (_ : unit) =>
  (EX (address: (@list Z)) ,
  “ (Spec plain address ) ”
  &&  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (address)) + 1 ) ((@app Z) (address) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (address)) + 1 ) 72 )))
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
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) = 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "ru" ) )) # Int  |-> (-1))
  **  ((( &( "p" ) )) # Int  |-> 4)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) <> 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "ru" ) )) # Int  |-> (-1))
  **  ((( &( "p" ) )) # Int  |-> 3)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) = 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "ru" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> 4)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_4 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) = 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "ru" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> 4)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) <> 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "ru" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> 3)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_6 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) <> 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "ru" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> 3)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (plain)))) (PreH2 : (1 <= ((@Zlength Z) (plain)))) (PreH3 : (((@Zlength Z) (plain)) <= 50)) (PreH4 : (Pre plain )) (PreH5 : (valid_string plain )) (PreH6 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH7 : ((string_length (plain)) < INT_MAX)),
  ((( &( "p" ) )) # Int  |->_)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (plain)))) (PreH2 : (1 <= ((@Zlength Z) (plain)))) (PreH3 : (((@Zlength Z) (plain)) <= 50)) (PreH4 : (Pre plain )) (PreH5 : (valid_string plain )) (PreH6 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH7 : ((string_length (plain)) < INT_MAX)),
  ((( &( "p" ) )) # Int  |->_)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (104 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 104) ”
.

Definition solver_safety_wit_9 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) = 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "p" ) )) # Int  |->_)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition solver_safety_wit_10 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) <> 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "p" ) )) # Int  |->_)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_11 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) = 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "ru" ) )) # Int  |-> (-1))
  **  ((( &( "p" ) )) # Int  |-> 4)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ ((4 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) = 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "ru" ) )) # Int  |-> (-1))
  **  ((( &( "p" ) )) # Int  |-> 4)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) <> 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "ru" ) )) # Int  |-> (-1))
  **  ((( &( "p" ) )) # Int  |-> 3)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ ((3 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) <> 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "ru" ) )) # Int  |-> (-1))
  **  ((( &( "p" ) )) # Int  |-> 3)
  **  (store_string s plain )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1 ) < n)) (PreH10 : ((Znth marker plain 0) = 114)) (PreH11 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = 0)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1 ) < n)) (PreH10 : ((Znth marker plain 0) = 114)) (PreH11 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = 0)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1 ) < n)) (PreH10 : ((Znth marker plain 0) = 114)) (PreH11 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = 0)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= i)) (PreH8 : (i <= marker)) (PreH9 : ((marker + 1 ) < n)) (PreH10 : ((Znth marker plain 0) = 114)) (PreH11 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH12 : (ru = (-1))) (PreH13 : (k = 0)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1 ) < n)) (PreH11 : ((Znth marker plain 0) = 114)) (PreH12 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = 0)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ False ”
.

Definition solver_safety_wit_20 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1 ) < n)) (PreH11 : ((Znth marker plain 0) = 114)) (PreH12 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = 0)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ False ”
.

Definition solver_safety_wit_21 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1 ) < n)) (PreH11 : ((Znth marker plain 0) = 114)) (PreH12 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (114 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 114) ”
.

Definition solver_safety_wit_22 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1 ) < n)) (PreH11 : ((Znth marker plain 0) = 114)) (PreH12 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (114 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 114) ”
.

Definition solver_safety_wit_23 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 3)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 4)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 4)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 3)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 4)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (117 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 117) ”
.

Definition solver_safety_wit_28 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 3)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (117 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 117) ”
.

Definition solver_safety_wit_29 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 4)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_30 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 4)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_31 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 3)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_32 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 3)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 3)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 3)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 4)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 4)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_38 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = 0)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_39 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_40 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_41 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_42 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_43 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_44 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_45 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_46 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_47 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (58 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 58) ”
.

Definition solver_safety_wit_48 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (58 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 58) ”
.

Definition solver_safety_wit_49 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_50 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_51 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_52 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_53 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition solver_safety_wit_54 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition solver_safety_wit_55 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition solver_safety_wit_56 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_57 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition solver_safety_wit_58 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_59 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition solver_safety_wit_60 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition solver_safety_wit_61 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((((k + 1 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((k + 1 ) + 1 ) + 1 )) ”
.

Definition solver_safety_wit_62 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_63 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((((k + 1 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((k + 1 ) + 1 ) + 1 )) ”
.

Definition solver_safety_wit_64 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_65 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_66 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_67 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_68 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_69 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_70 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_71 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_72 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_73 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (46 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 46) ”
.

Definition solver_safety_wit_74 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (46 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 46) ”
.

Definition solver_safety_wit_75 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_76 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_77 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_78 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_79 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (114 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 114) ”
.

Definition solver_safety_wit_80 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (114 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 114) ”
.

Definition solver_safety_wit_81 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition solver_safety_wit_82 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_83 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition solver_safety_wit_84 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_85 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (117 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 117) ”
.

Definition solver_safety_wit_86 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (117 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 117) ”
.

Definition solver_safety_wit_87 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((((k + 1 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((k + 1 ) + 1 ) + 1 )) ”
.

Definition solver_safety_wit_88 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_89 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((((k + 1 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((k + 1 ) + 1 ) + 1 )) ”
.

Definition solver_safety_wit_90 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_91 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (ru + 6 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ ((ru + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ru + 2 )) ”
.

Definition solver_safety_wit_92 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (ru + 6 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ ((ru + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ru + 2 )) ”
.

Definition solver_safety_wit_93 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (ru + 6 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_94 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (ru + 6 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_95 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition solver_safety_wit_96 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition solver_safety_wit_97 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_98 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_99 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_100 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_101 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((ru + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ru + 2 )) ”
.

Definition solver_safety_wit_102 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_103 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((ru + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ru + 2 )) ”
.

Definition solver_safety_wit_104 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_105 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_106 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_107 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_108 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_109 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_110 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_111 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_112 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_113 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (address: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : ((p + 1 ) <= ru)) (PreH7 : ((ru + 1 ) < n)) (PreH8 : (Spec plain address )) (PreH9 : (k = ((@Zlength Z) (address)))) (PreH10 : (0 <= k)) (PreH11 : (k < 72)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_114 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (address: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : ((p + 1 ) <= ru)) (PreH7 : ((ru + 1 ) < n)) (PreH8 : (Spec plain address )) (PreH9 : (k = ((@Zlength Z) (address)))) (PreH10 : (0 <= k)) (PreH11 : (k < 72)),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ru" ) )) # Int  |-> ru)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (plain)))) (PreH2 : (((@Zlength Z) (plain)) <= 50)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (plain)))) -> ((97 <= (Znth i plain 0)) /\ ((Znth i plain 0) <= 122)))) (PreH4 : (Pre plain )),
  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (1 <= ((@Zlength Z) (plain))) ”
  &&  “ (((@Zlength Z) (plain)) <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (valid_string plain ) ”
  &&  “ ((string_length (plain)) = ((@Zlength Z) (plain))) ”
  &&  “ ((string_length (plain)) < INT_MAX) ”
  &&  (store_string s plain )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (plain)))) (PreH2 : (((@Zlength Z) (plain)) <= 50)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (plain)))) -> ((97 <= (Znth i plain 0)) /\ ((Znth i plain 0) <= 122)))) (PreH4 : (Pre plain )),
  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((string_length (plain)) < INT_MAX) ”
  &&  “ ((string_length (plain)) = ((@Zlength Z) (plain))) ”
  &&  “ (valid_string plain ) ”
  &&  (CharArray.full s ((string_length (plain)) + 1 ) (c_string (plain)) )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (plain: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (plain)))) (PreH2 : (((@Zlength Z) (plain)) <= 50)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (plain)))) -> ((97 <= (Znth i plain 0)) /\ ((Znth i plain 0) <= 122)))) (PreH4 : (Pre plain )),
  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((string_length (plain)) < INT_MAX) ”
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (plain: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (plain)))) (PreH2 : (((@Zlength Z) (plain)) <= 50)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (plain)))) -> ((97 <= (Znth i plain 0)) /\ ((Znth i plain 0) <= 122)))) (PreH4 : (Pre plain )),
  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ ((string_length (plain)) = ((@Zlength Z) (plain))) ”
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (plain: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (plain)))) (PreH2 : (((@Zlength Z) (plain)) <= 50)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (plain)))) -> ((97 <= (Znth i plain 0)) /\ ((Znth i plain 0) <= 122)))) (PreH4 : (Pre plain )),
  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (valid_string plain ) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (plain: (@list Z)) (s: Z)  (PreH1 : (1 <= ((@Zlength Z) (plain)))) (PreH2 : (((@Zlength Z) (plain)) <= 50)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (plain)))) -> ((97 <= (Znth i plain 0)) /\ ((Znth i plain 0) <= 122)))) (PreH4 : (Pre plain )),
  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full s ((string_length (plain)) + 1 ) (c_string (plain)) )
.

Definition solver_entail_wit_2_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) = 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  (store_string s plain )
  **  (CharArray.undef_full out 72 )
|--
  EX (marker: Z) ,
  “ (retval = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (4 = 4) ”
  &&  “ (((@sublist Z) (0) (4) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((4 + 1 ) <= (4 + 1 )) ”
  &&  “ ((4 + 1 ) <= marker) ”
  &&  “ ((marker + 1 ) < retval) ”
  &&  “ ((Znth marker plain 0) = 114) ”
  &&  “ ((Znth (marker + 1 ) plain 0) = 117) ”
  &&  “ ((-1) = (-1)) ”
  &&  “ (0 = 0) ”
  &&  (CharArray.full s (retval + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (s: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) = 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  (CharArray.full s ((string_length (plain)) + 1 ) (c_string (plain)) )
|--
  EX (marker: Z) ,
  “ (retval = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (((@sublist Z) (0) (4) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((4 + 1 ) <= (4 + 1 )) ”
  &&  “ ((4 + 1 ) <= marker) ”
  &&  “ ((marker + 1 ) < retval) ”
  &&  “ ((Znth marker plain 0) = 114) ”
  &&  “ ((Znth (marker + 1 ) plain 0) = 117) ”
  &&  (CharArray.full s (retval + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_entail_wit_2_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) <> 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  (store_string s plain )
  **  (CharArray.undef_full out 72 )
|--
  EX (marker: Z) ,
  “ (retval = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (3 = 3) ”
  &&  “ (((@sublist Z) (0) (3) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((3 + 1 ) <= (3 + 1 )) ”
  &&  “ ((3 + 1 ) <= marker) ”
  &&  “ ((marker + 1 ) < retval) ”
  &&  “ ((Znth marker plain 0) = 114) ”
  &&  “ ((Znth (marker + 1 ) plain 0) = 117) ”
  &&  “ ((-1) = (-1)) ”
  &&  “ (0 = 0) ”
  &&  (CharArray.full s (retval + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (s: Z) (retval: Z)  (PreH1 : ((Znth 0 (c_string (plain)) 0) <> 104)) (PreH2 : (retval = (string_length (plain)))) (PreH3 : (1 <= ((@Zlength Z) (plain)))) (PreH4 : (((@Zlength Z) (plain)) <= 50)) (PreH5 : (Pre plain )) (PreH6 : (valid_string plain )) (PreH7 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH8 : ((string_length (plain)) < INT_MAX)),
  (CharArray.full s ((string_length (plain)) + 1 ) (c_string (plain)) )
|--
  EX (marker: Z) ,
  “ (retval = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (((@sublist Z) (0) (3) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((3 + 1 ) <= (3 + 1 )) ”
  &&  “ ((3 + 1 ) <= marker) ”
  &&  “ ((marker + 1 ) < retval) ”
  &&  “ ((Znth marker plain 0) = 114) ”
  &&  “ ((Znth (marker + 1 ) plain 0) = 117) ”
  &&  (CharArray.full s (retval + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_entail_wit_3_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 3)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((Znth i plain 0) = 114) ”
  &&  “ ((Znth (i + 1 ) plain 0) = 117) ”
  &&  “ (k = 0) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 3)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  TT && emp 
|--
  “ ((Znth (i + 1 ) plain 0) = 117) ”
  &&  “ ((Znth i plain 0) = 114) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 3)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  ((Znth (i + 1 ) plain 0) = 117)
.

Definition solver_entail_wit_3_1_split_goal_2 :=
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 3)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  ((Znth i plain 0) = 114)
.

Definition solver_entail_wit_3_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 4)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ ((Znth i plain 0) = 114) ”
  &&  “ ((Znth (i + 1 ) plain 0) = 117) ”
  &&  “ (k = 0) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 4)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  TT && emp 
|--
  “ ((Znth (i + 1 ) plain 0) = 117) ”
  &&  “ ((Znth i plain 0) = 114) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 4)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  ((Znth (i + 1 ) plain 0) = 117)
.

Definition solver_entail_wit_3_2_split_goal_2 :=
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 4)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  ((Znth i plain 0) = 114)
.

Definition solver_entail_wit_4_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 4)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  EX (marker_2: Z) ,
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= marker_2) ”
  &&  “ ((marker_2 + 1 ) < n) ”
  &&  “ ((Znth marker_2 plain 0) = 114) ”
  &&  “ ((Znth (marker_2 + 1 ) plain 0) = 117) ”
  &&  “ (ru = (-1)) ”
  &&  “ (k = 0) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 4)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  TT && emp 
|--
  EX (marker_2: Z) ,
  “ ((4 + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= marker_2) ”
  &&  “ ((marker_2 + 1 ) < ((@Zlength Z) (plain))) ”
  &&  “ ((Znth marker_2 plain 0) = 114) ”
  &&  “ ((Znth (marker_2 + 1 ) plain 0) = 117) ”
  &&  emp
).

Definition solver_entail_wit_4_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 3)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  EX (marker_2: Z) ,
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= marker_2) ”
  &&  “ ((marker_2 + 1 ) < n) ”
  &&  “ ((Znth marker_2 plain 0) = 114) ”
  &&  “ ((Znth (marker_2 + 1 ) plain 0) = 117) ”
  &&  “ (ru = (-1)) ”
  &&  “ (k = 0) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 3)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  TT && emp 
|--
  EX (marker_2: Z) ,
  “ ((3 + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= marker_2) ”
  &&  “ ((marker_2 + 1 ) < ((@Zlength Z) (plain))) ”
  &&  “ ((Znth marker_2 plain 0) = 114) ”
  &&  “ ((Znth (marker_2 + 1 ) plain 0) = 117) ”
  &&  emp
).

Definition solver_entail_wit_4_3 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 3)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  EX (marker_2: Z) ,
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= marker_2) ”
  &&  “ ((marker_2 + 1 ) < n) ”
  &&  “ ((Znth marker_2 plain 0) = 114) ”
  &&  “ ((Znth (marker_2 + 1 ) plain 0) = 117) ”
  &&  “ (ru = (-1)) ”
  &&  “ (k = 0) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 3)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  TT && emp 
|--
  EX (marker_2: Z) ,
  “ ((3 + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= marker_2) ”
  &&  “ ((marker_2 + 1 ) < ((@Zlength Z) (plain))) ”
  &&  “ ((Znth marker_2 plain 0) = 114) ”
  &&  “ ((Znth (marker_2 + 1 ) plain 0) = 117) ”
  &&  emp
).

Definition solver_entail_wit_4_4 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 4)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  EX (marker_2: Z) ,
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= marker_2) ”
  &&  “ ((marker_2 + 1 ) < n) ”
  &&  “ ((Znth marker_2 plain 0) = 114) ”
  &&  “ ((Znth (marker_2 + 1 ) plain 0) = 117) ”
  &&  “ (ru = (-1)) ”
  &&  “ (k = 0) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
) \/
(
forall (plain: (@list Z)) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH3 : ((i + 1 ) < n)) (PreH4 : (n = ((@Zlength Z) (plain)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (Pre plain )) (PreH8 : (p = 4)) (PreH9 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH10 : ((p + 1 ) <= i)) (PreH11 : (i <= marker)) (PreH12 : ((marker + 1 ) < n)) (PreH13 : ((Znth marker plain 0) = 114)) (PreH14 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH15 : (ru = (-1))) (PreH16 : (k = 0)),
  TT && emp 
|--
  EX (marker_2: Z) ,
  “ ((4 + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= marker_2) ”
  &&  “ ((marker_2 + 1 ) < ((@Zlength Z) (plain))) ”
  &&  “ ((Znth marker_2 plain 0) = 114) ”
  &&  “ ((Znth (marker_2 + 1 ) plain 0) = 117) ”
  &&  emp
).

Definition solver_entail_wit_5_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= p) ”
  &&  “ (k = 0) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (0) (plain)) )
  **  (CharArray.undef_seg out k 72 )
) \/
(
forall (plain: (@list Z)) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = 0)),
  (CharArray.undef_full out 72 )
|--
  (CharArray.seg out 0 k ((@sublist Z) (0) (0) (plain)) )
  **  (CharArray.undef_seg out k 72 )
).

Definition solver_entail_wit_5_1_split_goal_spatial :=
forall (plain: (@list Z)) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = 0)),
  (CharArray.undef_full out 72 )
|--
  (CharArray.seg out 0 k ((@sublist Z) (0) (0) (plain)) )
  **  (CharArray.undef_seg out k 72 )
.

Definition solver_entail_wit_5_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= p) ”
  &&  “ (k = 0) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (0) (plain)) )
  **  (CharArray.undef_seg out k 72 )
) \/
(
forall (plain: (@list Z)) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = 0)),
  (CharArray.undef_full out 72 )
|--
  (CharArray.seg out 0 k ((@sublist Z) (0) (0) (plain)) )
  **  (CharArray.undef_seg out k 72 )
).

Definition solver_entail_wit_5_2_split_goal_spatial :=
forall (plain: (@list Z)) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = 0)),
  (CharArray.undef_full out 72 )
|--
  (CharArray.seg out 0 k ((@sublist Z) (0) (0) (plain)) )
  **  (CharArray.undef_seg out k 72 )
.

Definition solver_entail_wit_6_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= p) ”
  &&  “ ((k + 1 ) = (i + 1 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (k + 1 ) ((@sublist Z) (0) ((i + 1 )) (plain)) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (plain))) ”
  &&  emp
).

Definition solver_entail_wit_6_1_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (plain)))
.

Definition solver_entail_wit_6_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= p) ”
  &&  “ ((k + 1 ) = (i + 1 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (k + 1 ) ((@sublist Z) (0) ((i + 1 )) (plain)) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (plain))) ”
  &&  emp
).

Definition solver_entail_wit_6_2_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (plain)))
.

Definition solver_entail_wit_7_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (p + 3 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))))) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))))
.

Definition solver_entail_wit_7_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (p + 3 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))))) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))))
.

Definition solver_entail_wit_8_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (p + 3 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= p) ”
  &&  “ (p <= ru) ”
  &&  “ (k = (p + 3 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (p) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (p + 3 ))),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (3) (3) (plain))))))) ”
  &&  emp
).

Definition solver_entail_wit_8_1_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (p + 3 ))),
  (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (3) (3) (plain)))))))
.

Definition solver_entail_wit_8_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (p + 3 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= p) ”
  &&  “ (p <= ru) ”
  &&  “ (k = (p + 3 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (p) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (p + 3 ))),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (4) (4) (plain))))))) ”
  &&  emp
).

Definition solver_entail_wit_8_2_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH7 : ((p + 1 ) <= ru)) (PreH8 : ((ru + 1 ) < n)) (PreH9 : ((Znth ru plain 0) = 114)) (PreH10 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH11 : (k = (p + 3 ))),
  (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z))))))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (4) (4) (plain)))))))
.

Definition solver_entail_wit_9_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ru) ”
  &&  “ ((k + 1 ) = ((i + 1 ) + 3 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) ((i + 1 )) (plain)))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (3) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (3) ((i + 1 )) (plain))))))) ”
  &&  emp
).

Definition solver_entail_wit_9_1_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (((@app Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (3) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (3) ((i + 1 )) (plain)))))))
.

Definition solver_entail_wit_9_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ru) ”
  &&  “ ((k + 1 ) = ((i + 1 ) + 3 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) ((i + 1 )) (plain)))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (4) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (4) ((i + 1 )) (plain))))))) ”
  &&  emp
).

Definition solver_entail_wit_9_2_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (((@app Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (4) (i) (plain))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (4) ((i + 1 )) (plain)))))))
.

Definition solver_entail_wit_10_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (ru + 6 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (3) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) ”
  &&  emp
).

Definition solver_entail_wit_10_1_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (3) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))))
.

Definition solver_entail_wit_10_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (ru + 6 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (((k + 1 ) + 1 ) + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (4) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) ”
  &&  emp
).

Definition solver_entail_wit_10_2_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (((@app Z) (((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (4) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z)))))) (((@cons Z) (117) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))))
.

Definition solver_entail_wit_11_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 2 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((ru + 2 ) <= (ru + 2 )) ”
  &&  “ ((ru + 2 ) <= n) ”
  &&  “ ((k + 1 ) = ((ru + 2 ) + 5 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((ru + 2 )) (plain)))))))))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((ru + 2 )) (plain))))))))))))) ”
  &&  emp
).

Definition solver_entail_wit_11_1_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (((@app Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((ru + 2 )) (plain)))))))))))))
.

Definition solver_entail_wit_11_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 2 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((ru + 2 ) <= (ru + 2 )) ”
  &&  “ ((ru + 2 ) <= n) ”
  &&  “ ((k + 1 ) = ((ru + 2 ) + 5 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((ru + 2 )) (plain)))))))))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((ru + 2 )) (plain))))))))))))) ”
  &&  emp
).

Definition solver_entail_wit_11_2_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (((@app Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))) (((@cons Z) (47) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((ru + 2 )) (plain)))))))))))))
.

Definition solver_entail_wit_12_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 2 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((ru + 2 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((k + 1 ) = ((i + 1 ) + 5 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((i + 1 )) (plain)))))))))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((i + 1 )) (plain))))))))))))) ”
  &&  emp
).

Definition solver_entail_wit_12_1_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (((@app Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((i + 1 )) (plain)))))))))))))
.

Definition solver_entail_wit_12_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 2 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((ru + 2 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((k + 1 ) = ((i + 1 ) + 5 )) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((i + 1 )) (plain)))))))))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((i + 1 )) (plain))))))))))))) ”
  &&  emp
).

Definition solver_entail_wit_12_2_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (((@app Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))) (((@cons Z) ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) = ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) ((i + 1 )) (plain)))))))))))))
.

Definition solver_entail_wit_13_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  EX (address: (@list Z)) ,
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ (Spec plain address ) ”
  &&  “ (k = ((@Zlength Z) (address))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 72) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
  **  (CharArray.undef_seg out k 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  TT && emp 
|--
  “ ((i + 5 ) = ((@Zlength Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))))) ”
  &&  “ (Spec plain ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) ) ”
  &&  emp
).

Definition solver_entail_wit_13_1_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  ((i + 5 ) = ((@Zlength Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))))))
.

Definition solver_entail_wit_13_1_split_goal_2 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (Spec plain ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
.

Definition solver_entail_wit_13_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  EX (address: (@list Z)) ,
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ (Spec plain address ) ”
  &&  “ (k = ((@Zlength Z) (address))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 72) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
  **  (CharArray.undef_seg out k 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  TT && emp 
|--
  “ ((i + 5 ) = ((@Zlength Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain))))))))))))))) ”
  &&  “ (Spec plain ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) ) ”
  &&  emp
).

Definition solver_entail_wit_13_2_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  ((i + 5 ) = ((@Zlength Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))))))
.

Definition solver_entail_wit_13_2_split_goal_2 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (Spec plain ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
.

Definition solver_entail_wit_13_3 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  EX (address: (@list Z)) ,
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ (Spec plain address ) ”
  &&  “ (k = ((@Zlength Z) (address))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 72) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
  **  (CharArray.undef_seg out k 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  TT && emp 
|--
  “ ((ru + 6 ) = ((@Zlength Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))))) ”
  &&  “ (Spec plain ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) ) ”
  &&  emp
).

Definition solver_entail_wit_13_3_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  ((ru + 6 ) = ((@Zlength Z) (((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))))))
.

Definition solver_entail_wit_13_3_split_goal_2 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (Spec plain ((@app Z) (((@sublist Z) (0) (3) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (3) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
.

Definition solver_entail_wit_13_4 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  EX (address: (@list Z)) ,
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ (Spec plain address ) ”
  &&  “ (k = ((@Zlength Z) (address))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 72) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
  **  (CharArray.undef_seg out k 72 )
) \/
(
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  TT && emp 
|--
  “ ((ru + 6 ) = ((@Zlength Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))))))))))) ”
  &&  “ (Spec plain ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) ) ”
  &&  emp
).

Definition solver_entail_wit_13_4_split_goal_1 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  ((ru + 6 ) = ((@Zlength Z) (((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))))))
.

Definition solver_entail_wit_13_4_split_goal_2 :=
forall (plain: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) >= n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (Spec plain ((@app Z) (((@sublist Z) (0) (4) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (4) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
.

Definition solver_return_wit_1 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (address: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : ((p + 1 ) <= ru)) (PreH7 : ((ru + 1 ) < n)) (PreH8 : (Spec plain address )) (PreH9 : (k = ((@Zlength Z) (address)))) (PreH10 : (0 <= k)) (PreH11 : (k < 72)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (address) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (address_2: (@list Z)) ,
  “ (Spec plain address_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (address_2)) + 1 ) ((@app Z) (address_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (address_2)) + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (s: Z) (out: Z) (address: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : ((p + 1 ) <= ru)) (PreH7 : ((ru + 1 ) < n)) (PreH8 : (Spec plain address )) (PreH9 : (k = ((@Zlength Z) (address)))) (PreH10 : (0 <= k)) (PreH11 : (k < 72)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (address) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (address_2: (@list Z)) ,
  “ (Spec plain address_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (address_2)) + 1 ) ((@app Z) (address_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (address_2)) + 1 ) 72 )
).

Definition solver_return_wit_2 :=
(
forall (plain: (@list Z)) (s: Z) (out: Z) (address: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : ((p + 1 ) <= ru)) (PreH7 : ((ru + 1 ) < n)) (PreH8 : (Spec plain address )) (PreH9 : (k = ((@Zlength Z) (address)))) (PreH10 : (0 <= k)) (PreH11 : (k < 72)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (address) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (address_2: (@list Z)) ,
  “ (Spec plain address_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (address_2)) + 1 ) ((@app Z) (address_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (address_2)) + 1 ) 72 )
) \/
(
forall (plain: (@list Z)) (s: Z) (out: Z) (address: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : ((p + 1 ) <= ru)) (PreH7 : ((ru + 1 ) < n)) (PreH8 : (Spec plain address )) (PreH9 : (k = ((@Zlength Z) (address)))) (PreH10 : (0 <= k)) (PreH11 : (k < 72)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (address) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (address_2: (@list Z)) ,
  “ (Spec plain address_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (plain)) + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (address_2)) + 1 ) ((@app Z) (address_2) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (address_2)) + 1 ) 72 )
).

Definition solver_partial_solve_wit_1 :=
forall (plain: (@list Z)) (s: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (plain)))) (PreH2 : (((@Zlength Z) (plain)) <= 50)) (PreH3 : (Pre plain )) (PreH4 : (valid_string plain )) (PreH5 : ((string_length (plain)) = ((@Zlength Z) (plain)))) (PreH6 : ((string_length (plain)) < INT_MAX)),
  (store_string s plain )
  **  (CharArray.undef_full out 72 )
|--
  “ (valid_string plain ) ”
  &&  “ ((string_length (plain)) < INT_MAX) ”
  &&  “ (1 <= ((@Zlength Z) (plain))) ”
  &&  “ (((@Zlength Z) (plain)) <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (valid_string plain ) ”
  &&  “ ((string_length (plain)) = ((@Zlength Z) (plain))) ”
  &&  “ ((string_length (plain)) < INT_MAX) ”
  &&  (store_string s plain )
  **  (CharArray.undef_full out 72 )
.

Definition solver_partial_solve_wit_2 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1 ) < n)) (PreH11 : ((Znth marker plain 0) = 114)) (PreH12 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= i) ”
  &&  “ (i <= marker) ”
  &&  “ ((marker + 1 ) < n) ”
  &&  “ ((Znth marker plain 0) = 114) ”
  &&  “ ((Znth (marker + 1 ) plain 0) = 117) ”
  &&  “ (ru = (-1)) ”
  &&  “ (k = 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
.

Definition solver_partial_solve_wit_3 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= i)) (PreH9 : (i <= marker)) (PreH10 : ((marker + 1 ) < n)) (PreH11 : ((Znth marker plain 0) = 114)) (PreH12 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH13 : (ru = (-1))) (PreH14 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= i) ”
  &&  “ (i <= marker) ”
  &&  “ ((marker + 1 ) < n) ”
  &&  “ ((Znth marker plain 0) = 114) ”
  &&  “ ((Znth (marker + 1 ) plain 0) = 117) ”
  &&  “ (ru = (-1)) ”
  &&  “ (k = 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
.

Definition solver_partial_solve_wit_4 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 4)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= i) ”
  &&  “ (i <= marker) ”
  &&  “ ((marker + 1 ) < n) ”
  &&  “ ((Znth marker plain 0) = 114) ”
  &&  “ ((Znth (marker + 1 ) plain 0) = 117) ”
  &&  “ (ru = (-1)) ”
  &&  “ (k = 0) ”
  &&  (((s + ((i + 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s (i + 1 ) 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
.

Definition solver_partial_solve_wit_5 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (marker: Z) (n: Z) (p: Z) (i: Z) (ru: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114)) (PreH2 : ((i + 1 ) < n)) (PreH3 : (n = ((@Zlength Z) (plain)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (Pre plain )) (PreH7 : (p = 3)) (PreH8 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH9 : ((p + 1 ) <= i)) (PreH10 : (i <= marker)) (PreH11 : ((marker + 1 ) < n)) (PreH12 : ((Znth marker plain 0) = 114)) (PreH13 : ((Znth (marker + 1 ) plain 0) = 117)) (PreH14 : (ru = (-1))) (PreH15 : (k = 0)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
|--
  “ ((Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0) = 114) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= i) ”
  &&  “ (i <= marker) ”
  &&  “ ((marker + 1 ) < n) ”
  &&  “ ((Znth marker plain 0) = 114) ”
  &&  “ ((Znth (marker + 1 ) plain 0) = 117) ”
  &&  “ (ru = (-1)) ”
  &&  “ (k = 0) ”
  &&  (((s + ((i + 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (i + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s (i + 1 ) 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 72 )
.

Definition solver_partial_solve_wit_6 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
.

Definition solver_partial_solve_wit_7 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
.

Definition solver_partial_solve_wit_8 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
.

Definition solver_partial_solve_wit_9 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
.

Definition solver_partial_solve_wit_10 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i >= p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
.

Definition solver_partial_solve_wit_11 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i >= p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@sublist Z) (0) (i) (plain)) )
.

Definition solver_partial_solve_wit_12 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (i >= p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_13 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (i >= p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_14 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (i >= p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((out + (((k + 1 ) + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_15 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= p)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (0 <= i)) (PreH13 : (i <= p)) (PreH14 : (k = i)),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (i >= p) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= p) ”
  &&  “ (k = i) ”
  &&  (((out + (((k + 1 ) + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (i) (plain))) (((@cons Z) (58) ((@nil Z)))))) (((@cons Z) (47) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_16 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
.

Definition solver_partial_solve_wit_17 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
.

Definition solver_partial_solve_wit_18 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
.

Definition solver_partial_solve_wit_19 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
.

Definition solver_partial_solve_wit_20 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i >= ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
.

Definition solver_partial_solve_wit_21 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i >= ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain)))))) )
.

Definition solver_partial_solve_wit_22 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (i >= ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_23 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (i >= ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  (CharArray.seg out 0 (k + 1 ) ((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_24 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (i >= ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((out + (((k + 1 ) + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_25 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i >= ru)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (p <= i)) (PreH13 : (i <= ru)) (PreH14 : (k = (i + 3 ))),
  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (i >= ru) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (p <= i) ”
  &&  “ (i <= ru) ”
  &&  “ (k = (i + 3 )) ”
  &&  (((out + (((k + 1 ) + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) 72 )
  **  (CharArray.seg out 0 ((k + 1 ) + 1 ) ((@app Z) (((@app Z) (((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@sublist Z) (p) (i) (plain))))))) (((@cons Z) (46) ((@nil Z)))))) (((@cons Z) (114) ((@nil Z))))) )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_26 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ ((ru + 2 ) < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (k = (ru + 6 )) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
.

Definition solver_partial_solve_wit_27 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : ((ru + 2 ) < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 1 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : (k = (ru + 6 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ ((ru + 2 ) < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ (k = (ru + 6 )) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z))))))))))))) )
.

Definition solver_partial_solve_wit_28 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 2 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((ru + 2 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = (i + 5 )) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
  **  (CharArray.undef_seg out k 72 )
.

Definition solver_partial_solve_wit_29 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 3)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (102) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 2 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((ru + 2 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = (i + 5 )) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
.

Definition solver_partial_solve_wit_30 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 2 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((ru + 2 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = (i + 5 )) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
  **  (CharArray.undef_seg out k 72 )
.

Definition solver_partial_solve_wit_31 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (n: Z) (p: Z) (ru: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (plain)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (Pre plain )) (PreH6 : (p = 4)) (PreH7 : (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z))))))))))) (PreH8 : ((p + 1 ) <= ru)) (PreH9 : ((ru + 2 ) < n)) (PreH10 : ((Znth ru plain 0) = 114)) (PreH11 : ((Znth (ru + 1 ) plain 0) = 117)) (PreH12 : ((ru + 2 ) <= i)) (PreH13 : (i <= n)) (PreH14 : (k = (i + 5 ))),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ (((@sublist Z) (0) (p) (plain)) = ((@cons Z) (104) (((@cons Z) (116) (((@cons Z) (116) (((@cons Z) (112) ((@nil Z)))))))))) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 2 ) < n) ”
  &&  “ ((Znth ru plain 0) = 114) ”
  &&  “ ((Znth (ru + 1 ) plain 0) = 117) ”
  &&  “ ((ru + 2 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (k = (i + 5 )) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k ((@app Z) (((@sublist Z) (0) (p) (plain))) (((@app Z) (((@cons Z) (58) (((@cons Z) (47) (((@cons Z) (47) ((@nil Z)))))))) (((@app Z) (((@sublist Z) (p) (ru) (plain))) (((@app Z) (((@cons Z) (46) (((@cons Z) (114) (((@cons Z) (117) ((@nil Z)))))))) (((@app Z) (((@cons Z) (47) ((@nil Z)))) (((@sublist Z) ((ru + 2 )) (i) (plain)))))))))))) )
.

Definition solver_partial_solve_wit_32 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (address: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 3)) (PreH6 : ((p + 1 ) <= ru)) (PreH7 : ((ru + 1 ) < n)) (PreH8 : (Spec plain address )) (PreH9 : (k = ((@Zlength Z) (address)))) (PreH10 : (0 <= k)) (PreH11 : (k < 72)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 3) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ (Spec plain address ) ”
  &&  “ (k = ((@Zlength Z) (address))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 72) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
.

Definition solver_partial_solve_wit_33 :=
forall (plain: (@list Z)) (s: Z) (out: Z) (address: (@list Z)) (n: Z) (p: Z) (ru: Z) (k: Z)  (PreH1 : (n = ((@Zlength Z) (plain)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50)) (PreH4 : (Pre plain )) (PreH5 : (p = 4)) (PreH6 : ((p + 1 ) <= ru)) (PreH7 : ((ru + 1 ) < n)) (PreH8 : (Spec plain address )) (PreH9 : (k = ((@Zlength Z) (address)))) (PreH10 : (0 <= k)) (PreH11 : (k < 72)),
  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
  **  (CharArray.undef_seg out k 72 )
|--
  “ (n = ((@Zlength Z) (plain))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (Pre plain ) ”
  &&  “ (p = 4) ”
  &&  “ ((p + 1 ) <= ru) ”
  &&  “ ((ru + 1 ) < n) ”
  &&  “ (Spec plain address ) ”
  &&  “ (k = ((@Zlength Z) (address))) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 72) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (k + 1 ) 72 )
  **  (CharArray.full s (n + 1 ) ((@app Z) (plain) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.seg out 0 k address )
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
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Axiom proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Axiom proof_of_solver_safety_wit_48 : solver_safety_wit_48.
Axiom proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Axiom proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Axiom proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Axiom proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Axiom proof_of_solver_safety_wit_53 : solver_safety_wit_53.
Axiom proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Axiom proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Axiom proof_of_solver_safety_wit_56 : solver_safety_wit_56.
Axiom proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Axiom proof_of_solver_safety_wit_58 : solver_safety_wit_58.
Axiom proof_of_solver_safety_wit_59 : solver_safety_wit_59.
Axiom proof_of_solver_safety_wit_60 : solver_safety_wit_60.
Axiom proof_of_solver_safety_wit_61 : solver_safety_wit_61.
Axiom proof_of_solver_safety_wit_62 : solver_safety_wit_62.
Axiom proof_of_solver_safety_wit_63 : solver_safety_wit_63.
Axiom proof_of_solver_safety_wit_64 : solver_safety_wit_64.
Axiom proof_of_solver_safety_wit_65 : solver_safety_wit_65.
Axiom proof_of_solver_safety_wit_66 : solver_safety_wit_66.
Axiom proof_of_solver_safety_wit_67 : solver_safety_wit_67.
Axiom proof_of_solver_safety_wit_68 : solver_safety_wit_68.
Axiom proof_of_solver_safety_wit_69 : solver_safety_wit_69.
Axiom proof_of_solver_safety_wit_70 : solver_safety_wit_70.
Axiom proof_of_solver_safety_wit_71 : solver_safety_wit_71.
Axiom proof_of_solver_safety_wit_72 : solver_safety_wit_72.
Axiom proof_of_solver_safety_wit_73 : solver_safety_wit_73.
Axiom proof_of_solver_safety_wit_74 : solver_safety_wit_74.
Axiom proof_of_solver_safety_wit_75 : solver_safety_wit_75.
Axiom proof_of_solver_safety_wit_76 : solver_safety_wit_76.
Axiom proof_of_solver_safety_wit_77 : solver_safety_wit_77.
Axiom proof_of_solver_safety_wit_78 : solver_safety_wit_78.
Axiom proof_of_solver_safety_wit_79 : solver_safety_wit_79.
Axiom proof_of_solver_safety_wit_80 : solver_safety_wit_80.
Axiom proof_of_solver_safety_wit_81 : solver_safety_wit_81.
Axiom proof_of_solver_safety_wit_82 : solver_safety_wit_82.
Axiom proof_of_solver_safety_wit_83 : solver_safety_wit_83.
Axiom proof_of_solver_safety_wit_84 : solver_safety_wit_84.
Axiom proof_of_solver_safety_wit_85 : solver_safety_wit_85.
Axiom proof_of_solver_safety_wit_86 : solver_safety_wit_86.
Axiom proof_of_solver_safety_wit_87 : solver_safety_wit_87.
Axiom proof_of_solver_safety_wit_88 : solver_safety_wit_88.
Axiom proof_of_solver_safety_wit_89 : solver_safety_wit_89.
Axiom proof_of_solver_safety_wit_90 : solver_safety_wit_90.
Axiom proof_of_solver_safety_wit_91 : solver_safety_wit_91.
Axiom proof_of_solver_safety_wit_92 : solver_safety_wit_92.
Axiom proof_of_solver_safety_wit_93 : solver_safety_wit_93.
Axiom proof_of_solver_safety_wit_94 : solver_safety_wit_94.
Axiom proof_of_solver_safety_wit_95 : solver_safety_wit_95.
Axiom proof_of_solver_safety_wit_96 : solver_safety_wit_96.
Axiom proof_of_solver_safety_wit_97 : solver_safety_wit_97.
Axiom proof_of_solver_safety_wit_98 : solver_safety_wit_98.
Axiom proof_of_solver_safety_wit_99 : solver_safety_wit_99.
Axiom proof_of_solver_safety_wit_100 : solver_safety_wit_100.
Axiom proof_of_solver_safety_wit_101 : solver_safety_wit_101.
Axiom proof_of_solver_safety_wit_102 : solver_safety_wit_102.
Axiom proof_of_solver_safety_wit_103 : solver_safety_wit_103.
Axiom proof_of_solver_safety_wit_104 : solver_safety_wit_104.
Axiom proof_of_solver_safety_wit_105 : solver_safety_wit_105.
Axiom proof_of_solver_safety_wit_106 : solver_safety_wit_106.
Axiom proof_of_solver_safety_wit_107 : solver_safety_wit_107.
Axiom proof_of_solver_safety_wit_108 : solver_safety_wit_108.
Axiom proof_of_solver_safety_wit_109 : solver_safety_wit_109.
Axiom proof_of_solver_safety_wit_110 : solver_safety_wit_110.
Axiom proof_of_solver_safety_wit_111 : solver_safety_wit_111.
Axiom proof_of_solver_safety_wit_112 : solver_safety_wit_112.
Axiom proof_of_solver_safety_wit_113 : solver_safety_wit_113.
Axiom proof_of_solver_safety_wit_114 : solver_safety_wit_114.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Axiom proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1.
Axiom proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2.
Axiom proof_of_solver_entail_wit_13_3 : solver_entail_wit_13_3.
Axiom proof_of_solver_entail_wit_13_4 : solver_entail_wit_13_4.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.
Axiom proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13.
Axiom proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14.
Axiom proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15.
Axiom proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16.
Axiom proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17.
Axiom proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18.
Axiom proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19.
Axiom proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20.
Axiom proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21.
Axiom proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22.
Axiom proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23.
Axiom proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24.
Axiom proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25.
Axiom proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26.
Axiom proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27.
Axiom proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28.
Axiom proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29.
Axiom proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30.
Axiom proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31.
Axiom proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32.
Axiom proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33.

End VC_Correct.
