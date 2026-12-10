From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i8;  * i8], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32;  * i8;  * i8], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as k), ((_ as x), (_ as y))))) =>
  (“ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (a + b )) ”
  &&  “ ((a + b ) <= 200000) ”
  &&  (CharArray.undef_full x ((a + b ) + 1 ) )
  **  (CharArray.undef_full y ((a + b ) + 1 ) )))
  (fun '((_ as a), ((_ as b), ((_ as k), ((_ as x), (_ as y))))) retval =>
(orp
  (EX (out: (@option ((@list Z) * (@list Z))))  (xs: (@list Z))  (ys: (@list Z))  (xbytes: (@list Z))  (ybytes: (@list Z)) ,
  “ (Spec a b k out ) ”
  &&  “ (out = ((@Some ((@list Z) * (@list Z))) (((@pair (@list Z) (@list Z)) (xs) (ys))))) ”
  &&  “ (retval = 1) ”
  &&  “ (((@Zlength Z) (xs)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ys)) = (a + b )) ”
  &&  “ (((@Zlength Z) (xbytes)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ybytes)) = (a + b )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (a + b ))) -> (((Znth i xbytes 0) = ((Znth i xs 0) + 48 )) /\ ((Znth i ybytes 0) = ((Znth i ys 0) + 48 )))) ”
  &&  (CharArray.full x ((a + b ) + 1 ) ((@app Z) (xbytes) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full y ((a + b ) + 1 ) ((@app Z) (ybytes) (((@cons Z) (0) ((@nil Z))))) ))
  (EX (out_2: (@option ((@list Z) * (@list Z)))) ,
  “ (Spec a b k out_2 ) ”
  &&  “ (out_2 = (@None ((@list Z) * (@list Z)))) ”
  &&  “ (retval = 0) ”
  &&  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) ))))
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
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z)  (PreH1 : (0 <= a)) (PreH2 : (1 <= b)) (PreH3 : (0 <= k)) (PreH4 : (k <= (a + b ))) (PreH5 : ((a + b ) <= 200000)),
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (CharArray.undef_full x ((a + b ) + 1 ) )
  **  (CharArray.undef_full y ((a + b ) + 1 ) )
|--
  “ ((a + b ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (a + b )) ”
.

Definition solver_safety_wit_2 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z)  (PreH1 : (0 <= a)) (PreH2 : (1 <= b)) (PreH3 : (0 <= k)) (PreH4 : (k <= (a + b ))) (PreH5 : ((a + b ) <= 200000)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> (a + b ))
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  (CharArray.undef_full x ((a + b ) + 1 ) )
  **  (CharArray.undef_full y ((a + b ) + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@repeat_Z Z) (49) (i))) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@repeat_Z Z) (49) (i))) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x i ((@repeat_Z Z) (49) (i)) )
  **  (CharArray.undef_seg x i (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_6 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x i ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b ))))) )
  **  (CharArray.undef_seg x i (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition solver_safety_wit_9 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x i ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b ))))) )
  **  (CharArray.undef_seg x i (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH10 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ ((n + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH10 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH10 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (k = 0)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (CanonicalGambit a b k )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k <> 0)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH11 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (a <> 0)) (PreH2 : (k <> 0)) (PreH3 : (n = (a + b ))) (PreH4 : (0 <= a)) (PreH5 : (1 <= b)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : (0 <= n)) (PreH10 : ((n + 1 ) < INT_MAX)) (PreH11 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH12 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_16 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (b >= 2)) (PreH2 : (a <> 0)) (PreH3 : (k <> 0)) (PreH4 : (n = (a + b ))) (PreH5 : (0 <= a)) (PreH6 : (1 <= b)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (n <= 200000)) (PreH10 : (0 <= n)) (PreH11 : ((n + 1 ) < INT_MAX)) (PreH12 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH13 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n - 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 2 )) ”
.

Definition solver_safety_wit_17 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (b >= 2)) (PreH2 : (a <> 0)) (PreH3 : (k <> 0)) (PreH4 : (n = (a + b ))) (PreH5 : (0 <= a)) (PreH6 : (1 <= b)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (n <= 200000)) (PreH10 : (0 <= n)) (PreH11 : ((n + 1 ) < INT_MAX)) (PreH12 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH13 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_18 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2 ))) (PreH9 : (GambitImpossible a b k )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = 0)) (PreH9 : (GambitImpossible a b k )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k <= a)) (PreH2 : (k <= (n - 2 ))) (PreH3 : (b >= 2)) (PreH4 : (a <> 0)) (PreH5 : (k <> 0)) (PreH6 : (n = (a + b ))) (PreH7 : (0 <= a)) (PreH8 : (1 <= b)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH15 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((b - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (b - 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k <= a)) (PreH2 : (k <= (n - 2 ))) (PreH3 : (b >= 2)) (PreH4 : (a <> 0)) (PreH5 : (k <> 0)) (PreH6 : (n = (a + b ))) (PreH7 : (0 <= a)) (PreH8 : (1 <= b)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH15 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k <= a)) (PreH2 : (k <= (n - 2 ))) (PreH3 : (b >= 2)) (PreH4 : (a <> 0)) (PreH5 : (k <> 0)) (PreH6 : (n = (a + b ))) (PreH7 : (0 <= a)) (PreH8 : (1 <= b)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH15 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> (b - 1 ))
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (((b - 1 ) + k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((b - 1 ) + k )) ”
.

Definition solver_safety_wit_24 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k > a)) (PreH2 : (k <= (n - 2 ))) (PreH3 : (b >= 2)) (PreH4 : (a <> 0)) (PreH5 : (k <> 0)) (PreH6 : (n = (a + b ))) (PreH7 : (0 <= a)) (PreH8 : (1 <= b)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH15 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k > a)) (PreH2 : (k <= (n - 2 ))) (PreH3 : (b >= 2)) (PreH4 : (a <> 0)) (PreH5 : (k <> 0)) (PreH6 : (n = (a + b ))) (PreH7 : (0 <= a)) (PreH8 : (1 <= b)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH15 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k > a)) (PreH2 : (k <= (n - 2 ))) (PreH3 : (b >= 2)) (PreH4 : (a <> 0)) (PreH5 : (k <> 0)) (PreH6 : (n = (a + b ))) (PreH7 : (0 <= a)) (PreH8 : (1 <= b)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH15 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "j" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (((n - 1 ) - k ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((n - 1 ) - k )) ”
.

Definition solver_safety_wit_27 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= (b - 1 ))) (PreH2 : ((b - 1 ) < ((b - 1 ) + k ))) (PreH3 : (((b - 1 ) + k ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "i" ) )) # Int  |-> (b - 1 ))
  **  ((( &( "j" ) )) # Int  |-> ((b - 1 ) + k ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition solver_safety_wit_28 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= ((n - 1 ) - k ))) (PreH2 : (((n - 1 ) - k ) < (n - 1 ))) (PreH3 : ((n - 1 ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "i" ) )) # Int  |-> ((n - 1 ) - k ))
  **  ((( &( "j" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (48 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 48) ”
.

Definition solver_safety_wit_29 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= (b - 1 ))) (PreH2 : ((b - 1 ) < ((b - 1 ) + k ))) (PreH3 : (((b - 1 ) + k ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@replace_Znth Z) ((b - 1 )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) )
  **  ((( &( "i" ) )) # Int  |-> (b - 1 ))
  **  ((( &( "j" ) )) # Int  |-> ((b - 1 ) + k ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_30 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= ((n - 1 ) - k ))) (PreH2 : (((n - 1 ) - k ) < (n - 1 ))) (PreH3 : ((n - 1 ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (((n - 1 ) - k )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) )
  **  ((( &( "i" ) )) # Int  |-> ((n - 1 ) - k ))
  **  ((( &( "j" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
|--
  “ (49 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 49) ”
.

Definition solver_safety_wit_31 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 < k)) (PreH8 : (0 < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2 ))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i ) = k)) (PreH15 : (k > a)) (PreH16 : (j = (n - 1 ))) (PreH17 : (i = (j - k ))) (PreH18 : (CanonicalGambit a b k )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (j) (49) (((@replace_Znth Z) (i) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 < k)) (PreH8 : (0 < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2 ))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i ) = k)) (PreH15 : (k <= a)) (PreH16 : (i = (b - 1 ))) (PreH17 : (j = (i + k ))) (PreH18 : (CanonicalGambit a b k )),
  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (j) (49) (((@replace_Znth Z) (i) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z)  (PreH1 : (0 <= a)) (PreH2 : (1 <= b)) (PreH3 : (0 <= k)) (PreH4 : (k <= (a + b ))) (PreH5 : ((a + b ) <= 200000)),
  (CharArray.undef_full x ((a + b ) + 1 ) )
  **  (CharArray.undef_full y ((a + b ) + 1 ) )
|--
  “ ((a + b ) = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (a + b )) ”
  &&  “ ((a + b ) <= 200000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= b) ”
  &&  (CharArray.full x 0 ((@repeat_Z Z) (49) (0)) )
  **  (CharArray.undef_seg x 0 ((a + b ) + 1 ) )
  **  (CharArray.undef_full y ((a + b ) + 1 ) )
) \/
(
forall (a: Z) (b: Z) (k: Z)  (PreH1 : (0 <= a)) (PreH2 : (1 <= b)) (PreH3 : (0 <= k)) (PreH4 : (k <= (a + b ))) (PreH5 : ((a + b ) <= 200000)),
  TT && emp 
|--
  “ (((@repeat_Z Z) (49) (0)) = (@nil Z)) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z)  (PreH1 : (0 <= a)) (PreH2 : (1 <= b)) (PreH3 : (0 <= k)) (PreH4 : (k <= (a + b ))) (PreH5 : ((a + b ) <= 200000)),
  (((@repeat_Z Z) (49) (0)) = (@nil Z))
.

Definition solver_entail_wit_2 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@repeat_Z Z) (49) (i))) (((@cons Z) (49) ((@nil Z))))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= b) ”
  &&  (CharArray.full x (i + 1 ) ((@repeat_Z Z) (49) ((i + 1 ))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (n: Z) (i: Z)  (PreH1 : (i < b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) (49) (i))) (((@cons Z) (49) ((@nil Z))))) = ((@repeat_Z Z) (49) ((i + 1 )))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (n: Z) (i: Z)  (PreH1 : (i < b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  (((@app Z) (((@repeat_Z Z) (49) (i))) (((@cons Z) (49) ((@nil Z))))) = ((@repeat_Z Z) (49) ((i + 1 ))))
.

Definition solver_entail_wit_3 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i >= b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  (CharArray.full x i ((@repeat_Z Z) (49) (i)) )
  **  (CharArray.undef_seg x i (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (b <= b) ”
  &&  “ (b <= n) ”
  &&  (CharArray.full x b ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((b - b ))))) )
  **  (CharArray.undef_seg x b (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (n: Z) (i: Z)  (PreH1 : (i >= b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  (CharArray.full x i ((@repeat_Z Z) (49) (i)) )
|--
  (CharArray.full x b ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((b - b ))))) )
).

Definition solver_entail_wit_3_split_goal_spatial :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (n: Z) (i: Z)  (PreH1 : (i >= b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  (CharArray.full x i ((@repeat_Z Z) (49) (i)) )
|--
  (CharArray.full x b ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((b - b ))))) )
.

Definition solver_entail_wit_4 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (48) ((@nil Z))))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (b <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  (CharArray.full x (i + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) (((i + 1 ) - b ))))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  TT && emp 
|--
  “ (((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (48) ((@nil Z))))) = ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) (((i + 1 ) - b )))))) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (48) ((@nil Z))))) = ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) (((i + 1 ) - b ))))))
.

Definition solver_entail_wit_5 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= n) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.undef_full y (n + 1 ) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = ((a + b ) + 1 )) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = ((a + b ) + 1 )) ”
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
.

Definition solver_entail_wit_5_split_goal_spatial :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x (i + 1 ) ((@app Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b )))))) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
.

Definition solver_entail_wit_6 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k = 0)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH11 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (n = (a + b )) ”
  &&  “ (k = 0) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (CanonicalGambit a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (n: Z)  (PreH1 : (k = 0)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH11 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  TT && emp 
|--
  “ (CanonicalGambit a b 0 ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (n: Z)  (PreH1 : (k = 0)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= n)) (PreH9 : ((n + 1 ) < INT_MAX)) (PreH10 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH11 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CanonicalGambit a b 0 )
.

Definition solver_entail_wit_7_1 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (b < 2)) (PreH2 : (a <> 0)) (PreH3 : (k <> 0)) (PreH4 : (n = (a + b ))) (PreH5 : (0 <= a)) (PreH6 : (1 <= b)) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (n <= 200000)) (PreH10 : (0 <= n)) (PreH11 : ((n + 1 ) < INT_MAX)) (PreH12 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH13 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  (“ (n = (a + b )) ”
  &&  “ (0 < k) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (k > (n - 2 )) ”
  &&  “ (GambitImpossible a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ))
  ||
  (“ (n = (a + b )) ”
  &&  “ (0 < k) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (b < 2) ”
  &&  “ (GambitImpossible a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ))
.

Definition solver_entail_wit_7_2 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (a = 0)) (PreH2 : (k <> 0)) (PreH3 : (n = (a + b ))) (PreH4 : (0 <= a)) (PreH5 : (1 <= b)) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (n <= 200000)) (PreH9 : (0 <= n)) (PreH10 : ((n + 1 ) < INT_MAX)) (PreH11 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH12 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  (“ (n = (a + b )) ”
  &&  “ (0 < k) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (k > (n - 2 )) ”
  &&  “ (GambitImpossible a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ))
  ||
  (“ (n = (a + b )) ”
  &&  “ (0 < k) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (b < 2) ”
  &&  “ (GambitImpossible a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ))
  ||
  (“ (n = (a + b )) ”
  &&  “ (0 < k) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (a = 0) ”
  &&  “ (GambitImpossible a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ))
.

Definition solver_entail_wit_7_3 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k > (n - 2 ))) (PreH2 : (b >= 2)) (PreH3 : (a <> 0)) (PreH4 : (k <> 0)) (PreH5 : (n = (a + b ))) (PreH6 : (0 <= a)) (PreH7 : (1 <= b)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (n <= 200000)) (PreH11 : (0 <= n)) (PreH12 : ((n + 1 ) < INT_MAX)) (PreH13 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH14 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (n = (a + b )) ”
  &&  “ (0 < k) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (k > (n - 2 )) ”
  &&  “ (GambitImpossible a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (n: Z)  (PreH1 : (k > (n - 2 ))) (PreH2 : (b >= 2)) (PreH3 : (a <> 0)) (PreH4 : (k <> 0)) (PreH5 : (n = (a + b ))) (PreH6 : (0 <= a)) (PreH7 : (1 <= b)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (n <= 200000)) (PreH11 : (0 <= n)) (PreH12 : ((n + 1 ) < INT_MAX)) (PreH13 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH14 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  TT && emp 
|--
  “ (GambitImpossible a b k ) ”
  &&  emp
).

Definition solver_entail_wit_7_3_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (n: Z)  (PreH1 : (k > (n - 2 ))) (PreH2 : (b >= 2)) (PreH3 : (a <> 0)) (PreH4 : (k <> 0)) (PreH5 : (n = (a + b ))) (PreH6 : (0 <= a)) (PreH7 : (1 <= b)) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (n <= 200000)) (PreH11 : (0 <= n)) (PreH12 : ((n + 1 ) < INT_MAX)) (PreH13 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH14 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (GambitImpossible a b k )
.

Definition solver_entail_wit_8_1 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k <= a)) (PreH2 : (k <= (n - 2 ))) (PreH3 : (b >= 2)) (PreH4 : (a <> 0)) (PreH5 : (k <> 0)) (PreH6 : (n = (a + b ))) (PreH7 : (0 <= a)) (PreH8 : (1 <= b)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH15 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "j" ) )) # Int  |-> ((b - 1 ) + k ))
  **  ((( &( "i" ) )) # Int  |-> (b - 1 ))
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= (b - 1 )) ”
  &&  “ ((b - 1 ) < ((b - 1 ) + k )) ”
  &&  “ (((b - 1 ) + k ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (b >= INT_MIN) ”
  &&  “ (a >= INT_MIN) ”
  &&  “ (k <= a) ”
  &&  “ (k <= (n - 2 )) ”
  &&  “ (b >= 2) ”
  &&  “ (a <> 0) ”
  &&  “ (k <> 0) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= n) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  ((( &( "i" ) )) # Int  |-> (b - 1 ))
  **  ((( &( "j" ) )) # Int  |-> ((b - 1 ) + k ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
.

Definition solver_entail_wit_8_2 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (k > a)) (PreH2 : (k <= (n - 2 ))) (PreH3 : (b >= 2)) (PreH4 : (a <> 0)) (PreH5 : (k <> 0)) (PreH6 : (n = (a + b ))) (PreH7 : (0 <= a)) (PreH8 : (1 <= b)) (PreH9 : (0 <= k)) (PreH10 : (k <= n)) (PreH11 : (n <= 200000)) (PreH12 : (0 <= n)) (PreH13 : ((n + 1 ) < INT_MAX)) (PreH14 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH15 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  ((( &( "j" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((n - 1 ) - k ))
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= ((n - 1 ) - k )) ”
  &&  “ (((n - 1 ) - k ) < (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (b >= INT_MIN) ”
  &&  “ (a >= INT_MIN) ”
  &&  “ (k > a) ”
  &&  “ (k <= (n - 2 )) ”
  &&  “ (b >= 2) ”
  &&  “ (a <> 0) ”
  &&  “ (k <> 0) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= n) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  ((( &( "i" ) )) # Int  |-> ((n - 1 ) - k ))
  **  ((( &( "j" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
.

Definition solver_entail_wit_9_1 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= (b - 1 ))) (PreH2 : ((b - 1 ) < ((b - 1 ) + k ))) (PreH3 : (((b - 1 ) + k ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (((b - 1 ) + k )) (49) (((@replace_Znth Z) ((b - 1 )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 < k) ”
  &&  “ (0 < a) ”
  &&  “ (2 <= b) ”
  &&  “ (k <= (n - 2 )) ”
  &&  “ (1 <= (b - 1 )) ”
  &&  “ ((b - 1 ) < ((b - 1 ) + k )) ”
  &&  “ (((b - 1 ) + k ) < n) ”
  &&  “ ((((b - 1 ) + k ) - (b - 1 ) ) = k) ”
  &&  “ (k <= a) ”
  &&  “ ((b - 1 ) = (b - 1 )) ”
  &&  “ (((b - 1 ) + k ) = ((b - 1 ) + k )) ”
  &&  “ (CanonicalGambit a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (((b - 1 ) + k )) (49) (((@replace_Znth Z) ((b - 1 )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (n: Z)  (PreH1 : (1 <= (b - 1 ))) (PreH2 : ((b - 1 ) < ((b - 1 ) + k ))) (PreH3 : (((b - 1 ) + k ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  TT && emp 
|--
  “ (CanonicalGambit a b k ) ”
  &&  emp
).

Definition solver_entail_wit_9_1_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (n: Z)  (PreH1 : (1 <= (b - 1 ))) (PreH2 : ((b - 1 ) < ((b - 1 ) + k ))) (PreH3 : (((b - 1 ) + k ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CanonicalGambit a b k )
.

Definition solver_entail_wit_9_2 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= ((n - 1 ) - k ))) (PreH2 : (((n - 1 ) - k ) < (n - 1 ))) (PreH3 : ((n - 1 ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@replace_Znth Z) ((n - 1 )) (49) (((@replace_Znth Z) (((n - 1 ) - k )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 < k) ”
  &&  “ (0 < a) ”
  &&  “ (2 <= b) ”
  &&  “ (k <= (n - 2 )) ”
  &&  “ (1 <= ((n - 1 ) - k )) ”
  &&  “ (((n - 1 ) - k ) < (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((n - 1 ) - ((n - 1 ) - k ) ) = k) ”
  &&  “ (k > a) ”
  &&  “ ((n - 1 ) = (n - 1 )) ”
  &&  “ (((n - 1 ) - k ) = ((n - 1 ) - k )) ”
  &&  “ (CanonicalGambit a b k ) ”
  &&  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@replace_Znth Z) ((n - 1 )) (49) (((@replace_Znth Z) (((n - 1 ) - k )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (n: Z)  (PreH1 : (1 <= ((n - 1 ) - k ))) (PreH2 : (((n - 1 ) - k ) < (n - 1 ))) (PreH3 : ((n - 1 ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  TT && emp 
|--
  “ (CanonicalGambit a b k ) ”
  &&  emp
).

Definition solver_entail_wit_9_2_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (n: Z)  (PreH1 : (1 <= ((n - 1 ) - k ))) (PreH2 : (((n - 1 ) - k ) < (n - 1 ))) (PreH3 : ((n - 1 ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CanonicalGambit a b k )
.

Definition solver_return_wit_1 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 < k)) (PreH8 : (0 < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2 ))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i ) = k)) (PreH15 : (k > a)) (PreH16 : (j = (n - 1 ))) (PreH17 : (i = (j - k ))) (PreH18 : (CanonicalGambit a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (j) (49) (((@replace_Znth Z) (i) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
|--
  EX (out: (@option ((@list Z) * (@list Z))))  (xs: (@list Z))  (ys: (@list Z))  (xbytes: (@list Z))  (ybytes: (@list Z)) ,
  “ (Spec a b k out ) ”
  &&  “ (out = ((@Some ((@list Z) * (@list Z))) (((@pair (@list Z) (@list Z)) (xs) (ys))))) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (xs)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ys)) = (a + b )) ”
  &&  “ (((@Zlength Z) (xbytes)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ybytes)) = (a + b )) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < (a + b ))) -> (((Znth i_2 xbytes 0) = ((Znth i_2 xs 0) + 48 )) /\ ((Znth i_2 ybytes 0) = ((Znth i_2 ys 0) + 48 )))) ”
  &&  (CharArray.full x ((a + b ) + 1 ) ((@app Z) (xbytes) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full y ((a + b ) + 1 ) ((@app Z) (ybytes) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 < k)) (PreH8 : (0 < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2 ))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i ) = k)) (PreH15 : (k > a)) (PreH16 : (j = (n - 1 ))) (PreH17 : (i = (j - k ))) (PreH18 : (CanonicalGambit a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (j) (49) (((@replace_Znth Z) (i) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
|--
  EX (xs: (@list Z))  (ys: (@list Z))  (xbytes: (@list Z))  (ybytes: (@list Z)) ,
  “ (Spec a b k ((@Some ((@list Z) * (@list Z))) (((@pair (@list Z) (@list Z)) (xs) (ys)))) ) ”
  &&  “ (((@Zlength Z) (xs)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ys)) = (a + b )) ”
  &&  “ (((@Zlength Z) (xbytes)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ybytes)) = (a + b )) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < (a + b ))) -> (((Znth i_2 xbytes 0) = ((Znth i_2 xs 0) + 48 )) /\ ((Znth i_2 ybytes 0) = ((Znth i_2 ys 0) + 48 )))) ”
  &&  (CharArray.full x ((a + b ) + 1 ) ((@app Z) (xbytes) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full y ((a + b ) + 1 ) ((@app Z) (ybytes) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_return_wit_2 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 < k)) (PreH8 : (0 < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2 ))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i ) = k)) (PreH15 : (k <= a)) (PreH16 : (i = (b - 1 ))) (PreH17 : (j = (i + k ))) (PreH18 : (CanonicalGambit a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (j) (49) (((@replace_Znth Z) (i) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
|--
  EX (out: (@option ((@list Z) * (@list Z))))  (xs: (@list Z))  (ys: (@list Z))  (xbytes: (@list Z))  (ybytes: (@list Z)) ,
  “ (Spec a b k out ) ”
  &&  “ (out = ((@Some ((@list Z) * (@list Z))) (((@pair (@list Z) (@list Z)) (xs) (ys))))) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (xs)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ys)) = (a + b )) ”
  &&  “ (((@Zlength Z) (xbytes)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ybytes)) = (a + b )) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < (a + b ))) -> (((Znth i_2 xbytes 0) = ((Znth i_2 xs 0) + 48 )) /\ ((Znth i_2 ybytes 0) = ((Znth i_2 ys 0) + 48 )))) ”
  &&  (CharArray.full x ((a + b ) + 1 ) ((@app Z) (xbytes) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full y ((a + b ) + 1 ) ((@app Z) (ybytes) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z) (j: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 < k)) (PreH8 : (0 < a)) (PreH9 : (2 <= b)) (PreH10 : (k <= (n - 2 ))) (PreH11 : (1 <= i)) (PreH12 : (i < j)) (PreH13 : (j < n)) (PreH14 : ((j - i ) = k)) (PreH15 : (k <= a)) (PreH16 : (i = (b - 1 ))) (PreH17 : (j = (i + k ))) (PreH18 : (CanonicalGambit a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (j) (49) (((@replace_Znth Z) (i) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))))) )
|--
  EX (xs: (@list Z))  (ys: (@list Z))  (xbytes: (@list Z))  (ybytes: (@list Z)) ,
  “ (Spec a b k ((@Some ((@list Z) * (@list Z))) (((@pair (@list Z) (@list Z)) (xs) (ys)))) ) ”
  &&  “ (((@Zlength Z) (xs)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ys)) = (a + b )) ”
  &&  “ (((@Zlength Z) (xbytes)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ybytes)) = (a + b )) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < (a + b ))) -> (((Znth i_2 xbytes 0) = ((Znth i_2 xs 0) + 48 )) /\ ((Znth i_2 ybytes 0) = ((Znth i_2 ys 0) + 48 )))) ”
  &&  (CharArray.full x ((a + b ) + 1 ) ((@app Z) (xbytes) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full y ((a + b ) + 1 ) ((@app Z) (ybytes) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_return_wit_3 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2 ))) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  EX (out: (@option ((@list Z) * (@list Z)))) ,
  “ (Spec a b k out ) ”
  &&  “ (out = (@None ((@list Z) * (@list Z)))) ”
  &&  “ (0 = 0) ”
  &&  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2 ))) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (Spec a b k (@None ((@list Z) * (@list Z))) ) ”
  &&  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
).

Definition solver_return_wit_3_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2 ))) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (Spec a b k (@None ((@list Z) * (@list Z))) ) ”
.

Definition solver_return_wit_3_split_goal_spatial :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (k > (n - 2 ))) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
.

Definition solver_return_wit_4 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  EX (out: (@option ((@list Z) * (@list Z)))) ,
  “ (Spec a b k out ) ”
  &&  “ (out = (@None ((@list Z) * (@list Z)))) ”
  &&  “ (0 = 0) ”
  &&  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (Spec a b k (@None ((@list Z) * (@list Z))) ) ”
  &&  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
).

Definition solver_return_wit_4_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (Spec a b k (@None ((@list Z) * (@list Z))) ) ”
.

Definition solver_return_wit_4_split_goal_spatial :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b < 2)) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
.

Definition solver_return_wit_5 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = 0)) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  EX (out: (@option ((@list Z) * (@list Z)))) ,
  “ (Spec a b k out ) ”
  &&  “ (out = (@None ((@list Z) * (@list Z)))) ”
  &&  “ (0 = 0) ”
  &&  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = 0)) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (Spec 0 b k (@None ((@list Z) * (@list Z))) ) ”
  &&  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
).

Definition solver_return_wit_5_split_goal_1 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = 0)) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (Spec 0 b k (@None ((@list Z) * (@list Z))) ) ”
.

Definition solver_return_wit_5_split_goal_spatial :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 < k)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (a = 0)) (PreH9 : (GambitImpossible a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  (CharArray.full_shape x ((a + b ) + 1 ) )
  **  (CharArray.full_shape y ((a + b ) + 1 ) )
.

Definition solver_return_wit_6 :=
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (k = 0)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (CanonicalGambit a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  EX (out: (@option ((@list Z) * (@list Z))))  (xs: (@list Z))  (ys: (@list Z))  (xbytes: (@list Z))  (ybytes: (@list Z)) ,
  “ (Spec a b k out ) ”
  &&  “ (out = ((@Some ((@list Z) * (@list Z))) (((@pair (@list Z) (@list Z)) (xs) (ys))))) ”
  &&  “ (1 = 1) ”
  &&  “ (((@Zlength Z) (xs)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ys)) = (a + b )) ”
  &&  “ (((@Zlength Z) (xbytes)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ybytes)) = (a + b )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (a + b ))) -> (((Znth i xbytes 0) = ((Znth i xs 0) + 48 )) /\ ((Znth i ybytes 0) = ((Znth i ys 0) + 48 )))) ”
  &&  (CharArray.full x ((a + b ) + 1 ) ((@app Z) (xbytes) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full y ((a + b ) + 1 ) ((@app Z) (ybytes) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (k = 0)) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (CanonicalGambit a b k )),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  EX (xs: (@list Z))  (ys: (@list Z))  (xbytes: (@list Z))  (ybytes: (@list Z)) ,
  “ (Spec a b k ((@Some ((@list Z) * (@list Z))) (((@pair (@list Z) (@list Z)) (xs) (ys)))) ) ”
  &&  “ (((@Zlength Z) (xs)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ys)) = (a + b )) ”
  &&  “ (((@Zlength Z) (xbytes)) = (a + b )) ”
  &&  “ (((@Zlength Z) (ybytes)) = (a + b )) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (a + b ))) -> (((Znth i xbytes 0) = ((Znth i xs 0) + 48 )) /\ ((Znth i ybytes 0) = ((Znth i ys 0) + 48 )))) ”
  &&  (CharArray.full x ((a + b ) + 1 ) ((@app Z) (xbytes) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full y ((a + b ) + 1 ) ((@app Z) (ybytes) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_partial_solve_wit_1 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < b)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (0 <= i)) (PreH9 : (i <= b)),
  (CharArray.full x i ((@repeat_Z Z) (49) (i)) )
  **  (CharArray.undef_seg x i (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (i < b) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= b) ”
  &&  (((x + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  (CharArray.full x i ((@repeat_Z Z) (49) (i)) )
  **  (CharArray.undef_full y (n + 1 ) )
.

Definition solver_partial_solve_wit_2 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x i ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b ))))) )
  **  (CharArray.undef_seg x i (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (i < n) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (b <= i) ”
  &&  “ (i <= n) ”
  &&  (((x + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg x (i + 1 ) (n + 1 ) )
  **  (CharArray.full x i ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b ))))) )
  **  (CharArray.undef_full y (n + 1 ) )
.

Definition solver_partial_solve_wit_3 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = (a + b ))) (PreH3 : (0 <= a)) (PreH4 : (1 <= b)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : (n <= 200000)) (PreH8 : (b <= i)) (PreH9 : (i <= n)),
  (CharArray.full x i ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b ))))) )
  **  (CharArray.undef_seg x i (n + 1 ) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (i >= n) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (b <= i) ”
  &&  “ (i <= n) ”
  &&  (((x + (n * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i x n i (n + 1 ) )
  **  (CharArray.full x i ((@app Z) (((@repeat_Z Z) (49) (b))) (((@repeat_Z Z) (48) ((i - b ))))) )
  **  (CharArray.undef_full y (n + 1 ) )
.

Definition solver_partial_solve_wit_4 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (n = (a + b ))) (PreH2 : (0 <= a)) (PreH3 : (1 <= b)) (PreH4 : (0 <= k)) (PreH5 : (k <= n)) (PreH6 : (n <= 200000)) (PreH7 : (0 <= n)) (PreH8 : ((n + 1 ) < INT_MAX)) (PreH9 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH10 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.undef_full y (n + 1 ) )
|--
  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  “ (0 <= (n + 1 )) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= n) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  (CharArray.undef_full y (n + 1 ) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
.

Definition solver_partial_solve_wit_5 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= (b - 1 ))) (PreH2 : ((b - 1 ) < ((b - 1 ) + k ))) (PreH3 : (((b - 1 ) + k ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (1 <= (b - 1 )) ”
  &&  “ ((b - 1 ) < ((b - 1 ) + k )) ”
  &&  “ (((b - 1 ) + k ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (b >= INT_MIN) ”
  &&  “ (a >= INT_MIN) ”
  &&  “ (k <= a) ”
  &&  “ (k <= (n - 2 )) ”
  &&  “ (b >= 2) ”
  &&  “ (a <> 0) ”
  &&  “ (k <> 0) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= n) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  (((y + ((b - 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i y (b - 1 ) 0 (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
.

Definition solver_partial_solve_wit_6 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= ((n - 1 ) - k ))) (PreH2 : (((n - 1 ) - k ) < (n - 1 ))) (PreH3 : ((n - 1 ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (1 <= ((n - 1 ) - k )) ”
  &&  “ (((n - 1 ) - k ) < (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (b >= INT_MIN) ”
  &&  “ (a >= INT_MIN) ”
  &&  “ (k > a) ”
  &&  “ (k <= (n - 2 )) ”
  &&  “ (b >= 2) ”
  &&  “ (a <> 0) ”
  &&  “ (k <> 0) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= n) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  (((y + (((n - 1 ) - k ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i y ((n - 1 ) - k ) 0 (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
.

Definition solver_partial_solve_wit_7 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= (b - 1 ))) (PreH2 : ((b - 1 ) < ((b - 1 ) + k ))) (PreH3 : (((b - 1 ) + k ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k <= a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@replace_Znth Z) ((b - 1 )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (1 <= (b - 1 )) ”
  &&  “ ((b - 1 ) < ((b - 1 ) + k )) ”
  &&  “ (((b - 1 ) + k ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (b >= INT_MIN) ”
  &&  “ (a >= INT_MIN) ”
  &&  “ (k <= a) ”
  &&  “ (k <= (n - 2 )) ”
  &&  “ (b >= 2) ”
  &&  “ (a <> 0) ”
  &&  “ (k <> 0) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= n) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  (((y + (((b - 1 ) + k ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i y ((b - 1 ) + k ) 0 (n + 1 ) ((@replace_Znth Z) ((b - 1 )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
.

Definition solver_partial_solve_wit_8 :=
forall (a: Z) (b: Z) (k: Z) (x: Z) (y: Z) (n: Z)  (PreH1 : (1 <= ((n - 1 ) - k ))) (PreH2 : (((n - 1 ) - k ) < (n - 1 ))) (PreH3 : ((n - 1 ) < n)) (PreH4 : (k <= INT_MAX)) (PreH5 : (b <= INT_MAX)) (PreH6 : (a <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (b >= INT_MIN)) (PreH9 : (a >= INT_MIN)) (PreH10 : (k > a)) (PreH11 : (k <= (n - 2 ))) (PreH12 : (b >= 2)) (PreH13 : (a <> 0)) (PreH14 : (k <> 0)) (PreH15 : (n = (a + b ))) (PreH16 : (0 <= a)) (PreH17 : (1 <= b)) (PreH18 : (0 <= k)) (PreH19 : (k <= n)) (PreH20 : (n <= 200000)) (PreH21 : (0 <= n)) (PreH22 : ((n + 1 ) < INT_MAX)) (PreH23 : (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )) (PreH24 : (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 ))),
  (CharArray.full y (n + 1 ) ((@replace_Znth Z) (((n - 1 ) - k )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
|--
  “ (1 <= ((n - 1 ) - k )) ”
  &&  “ (((n - 1 ) - k ) < (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (k <= INT_MAX) ”
  &&  “ (b <= INT_MAX) ”
  &&  “ (a <= INT_MAX) ”
  &&  “ (k >= INT_MIN) ”
  &&  “ (b >= INT_MIN) ”
  &&  “ (a >= INT_MIN) ”
  &&  “ (k > a) ”
  &&  “ (k <= (n - 2 )) ”
  &&  “ (b >= 2) ”
  &&  “ (a <> 0) ”
  &&  “ (k <> 0) ”
  &&  “ (n = (a + b )) ”
  &&  “ (0 <= a) ”
  &&  “ (1 <= b) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= n) ”
  &&  “ ((n + 1 ) < INT_MAX) ”
  &&  “ (all_ascii ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) ) ”
  &&  “ (((@Zlength Z) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) = (n + 1 )) ”
  &&  (((y + ((n - 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i y (n - 1 ) 0 (n + 1 ) ((@replace_Znth Z) (((n - 1 ) - k )) (48) (((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))))) )
  **  (CharArray.full x (n + 1 ) ((@app Z) (((@repeat_Z Z) (49) (b))) (((@app Z) (((@repeat_Z Z) (48) (a))) (((@cons Z) (0) ((@nil Z))))))) )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
Axiom proof_of_solver_return_wit_5 : solver_return_wit_5.
Axiom proof_of_solver_return_wit_6 : solver_return_wit_6.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.

End VC_Correct.
