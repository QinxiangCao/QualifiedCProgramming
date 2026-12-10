From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (left: (@list Z)),
ALL (right: (@list Z)),
HoareFun ([ * i32; i32;  * i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as b), (_ as m)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i left 0)) /\ ((Znth i left 0) <= 1000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i right 0)) /\ ((Znth i right 0) <= 1000))) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )))
  (fun '((_ as a), ((_ as n), ((_ as b), (_ as m)))) retval =>
(orp
  (EX (out: (@option (@list Z))) ,
  “ (Spec left right out ) ”
  &&  “ (out = (@None (@list Z))) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
  (EX (out_2: (@option (@list Z))) ,
  “ (Spec left right out_2 ) ”
  &&  “ (out_2 = ((@Some (@list Z)) (((@cons Z) (retval) ((@nil Z)))))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))))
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
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (m = ((@Zlength Z) (right)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH9 : (0 <= (1001 * sizeof(CHAR)))) (PreH10 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (m = ((@Zlength Z) (right)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH9 : (0 <= (1001 * sizeof(CHAR)))) (PreH10 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (( &( "seen" ) ) + (0 * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= (1001 * sizeof(CHAR)))) (PreH11 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((1001 * sizeof(CHAR)))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (CharArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) )
  **  (IntArray.full a n left )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m right )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (CharArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) )
  **  (IntArray.full a n left )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m right )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (IntArray.full a n left )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) = 0)),
  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full b m right )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n left )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) = 0)),
  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full b m right )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n left )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i left 0)) /\ ((Znth i left 0) <= 1000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i right 0)) /\ ((Znth i right 0) <= 1000)))) (PreH7 : (n = ((@Zlength Z) (left)))) (PreH8 : (m = ((@Zlength Z) (right)))),
  (CharArray.undef_full ( &( "seen" ) ) 1001 )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= (1001 * sizeof(CHAR))) ”
  &&  “ ((1001 * sizeof(CHAR)) < INT_MAX) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i left 0)) /\ ((Znth i left 0) <= 1000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i right 0)) /\ ((Znth i right 0) <= 1000)))) (PreH7 : (n = ((@Zlength Z) (left)))) (PreH8 : (m = ((@Zlength Z) (right)))),
  (CharArray.undef_full ( &( "seen" ) ) 1001 )
|--
  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
).

Definition solver_entail_wit_1_split_goal_spatial :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i left 0)) /\ ((Znth i left 0) <= 1000)))) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((1 <= (Znth i right 0)) /\ ((Znth i right 0) <= 1000)))) (PreH7 : (n = ((@Zlength Z) (left)))) (PreH8 : (m = ((@Zlength Z) (right)))),
  (CharArray.undef_full ( &( "seen" ) ) 1001 )
|--
  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
.

Definition solver_entail_wit_2 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (( &( "seen" ) ) + (0 * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= (1001 * sizeof(CHAR)))) (PreH11 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  (CharArray.full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((1001 * sizeof(CHAR)))) )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  EX (seen_l: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < 0)) /\ ((Znth k left 0) = v))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (retval: Z)  (PreH1 : (retval = (( &( "seen" ) ) + (0 * sizeof(CHAR))))) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= (1001 * sizeof(CHAR)))) (PreH11 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  (CharArray.full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((1001 * sizeof(CHAR)))) )
|--
  EX (seen_l: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < 0)) /\ ((Znth k left 0) = v))) ”
  &&  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
).

Definition solver_entail_wit_3 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (CharArray.full ( &( "seen" ) ) 1001 ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  EX (seen_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l_2 0) = 0) \/ ((Znth v seen_l_2 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (Znth k left 0) seen_l_2 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l_2 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth k left 0) = v))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l_2 )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  TT && emp 
|--
  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (Znth k left 0) ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1)) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 0) \/ ((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)))) = 1001) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < (i + 1 ))) /\ ((Znth k left 0) = v)))
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (Znth k left 0) ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1))
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 0) \/ ((Znth v ((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)) 0) = 1)))
.

Definition solver_entail_wit_3_split_goal_4 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (((@Zlength Z) (((@replace_Znth Z) ((Znth i left 0)) (1) (seen_l)))) = 1001)
.

Definition solver_entail_wit_4 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  EX (seen_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l_2 0) = 0) \/ ((Znth v seen_l_2 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l_2 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l_2 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k right 0) seen_l_2 0) = 0)) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l_2 )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k right 0) seen_l 0) = 0)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ((Znth (Znth k right 0) seen_l 0) = 0))
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))
.

Definition solver_entail_wit_4_split_goal_3 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))
.

Definition solver_entail_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) = 0)),
  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full b m right )
  **  (IntArray.full a n left )
|--
  EX (seen_l_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l_2 0) = 0) \/ ((Znth v seen_l_2 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l_2 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l_2 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth (Znth k right 0) seen_l_2 0) = 0)) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l_2 )
.

Definition solver_return_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
|--
  (EX (out: (@option (@list Z))) ,
  “ (Spec left right out ) ”
  &&  “ (out = (@None (@list Z))) ”
  &&  “ (0 = 0) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
  ||
  (EX (out_2: (@option (@list Z))) ,
  “ (Spec left right out_2 ) ”
  &&  “ (out_2 = ((@Some (@list Z)) (((@cons Z) (0) ((@nil Z)))))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
.

Definition solver_return_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) <> 0)),
  (IntArray.full b m right )
  **  (IntArray.full a n left )
|--
  (EX (out: (@option (@list Z))) ,
  “ (Spec left right out ) ”
  &&  “ (out = (@None (@list Z))) ”
  &&  “ ((Znth j right 0) = 0) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
  ||
  (EX (out_2: (@option (@list Z))) ,
  “ (Spec left right out_2 ) ”
  &&  “ (out_2 = ((@Some (@list Z)) (((@cons Z) ((Znth j right 0)) ((@nil Z)))))) ”
  &&  (IntArray.full a n left )
  **  (IntArray.full b m right ))
.

Definition solver_partial_solve_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 1000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 1000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (m = ((@Zlength Z) (right)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH9 : (0 <= (1001 * sizeof(CHAR)))) (PreH10 : ((1001 * sizeof(CHAR)) < INT_MAX)),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
|--
  “ (0 <= (1001 * sizeof(CHAR))) ”
  &&  “ ((1001 * sizeof(CHAR)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 127) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= (1001 * sizeof(CHAR))) ”
  &&  “ ((1001 * sizeof(CHAR)) < INT_MAX) ”
  &&  (CharArray.undef_full (( &( "seen" ) ) + (0 * sizeof(CHAR))) (1001 * sizeof(CHAR)) )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
.

Definition solver_partial_solve_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v))) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i left 0))
  **  (IntArray.missing_i a i 0 n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
.

Definition solver_partial_solve_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v)))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < i)) /\ ((Znth k left 0) = v))) ”
  &&  (((( &( "seen" ) ) + ((Znth i left 0) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i ( &( "seen" ) ) (Znth i left 0) 0 1001 seen_l )
  **  (IntArray.full a n left )
  **  (IntArray.full b m right )
.

Definition solver_partial_solve_wit_4 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))),
  (IntArray.full a n left )
  **  (IntArray.full b m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (j < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0)) ”
  &&  (((b + (j * sizeof(INT)))) # Int  |-> (Znth j right 0))
  **  (IntArray.missing_i b j 0 m right )
  **  (IntArray.full a n left )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
.

Definition solver_partial_solve_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))),
  (IntArray.full b m right )
  **  (IntArray.full a n left )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
|--
  “ (j < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0)) ”
  &&  (((( &( "seen" ) ) + ((Znth j right 0) * sizeof(CHAR)))) # Char  |-> (Znth (Znth j right 0) seen_l 0))
  **  (CharArray.missing_i ( &( "seen" ) ) (Znth j right 0) 0 1001 seen_l )
  **  (IntArray.full b m right )
  **  (IntArray.full a n left )
.

Definition solver_partial_solve_wit_6 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (n: Z) (b: Z) (m: Z) (seen_l: (@list Z)) (j: Z)  (PreH1 : (j < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 1000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 1000)) (PreH6 : (n = ((@Zlength Z) (left)))) (PreH7 : (m = ((@Zlength Z) (right)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000)))) (PreH10 : (0 <= j)) (PreH11 : (j <= m)) (PreH12 : (((@Zlength Z) (seen_l)) = 1001)) (PreH13 : forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1))) (PreH15 : forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0))) (PreH17 : ((Znth (Znth j right 0) seen_l 0) <> 0)),
  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full b m right )
  **  (IntArray.full a n left )
|--
  “ (j < m) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 1000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 1000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (m = ((@Zlength Z) (right))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k left 0)) /\ ((Znth k left 0) <= 1000))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((1 <= (Znth k right 0)) /\ ((Znth k right 0) <= 1000))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (((@Zlength Z) (seen_l)) = 1001) ”
  &&  “ forall (v : Z), (((0 <= v) /\ (v < 1001)) -> (((Znth v seen_l 0) = 0) \/ ((Znth v seen_l 0) = 1))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((Znth (Znth k left 0) seen_l 0) = 1)) ”
  &&  “ forall (v : Z), ((((0 <= v) /\ (v < 1001)) /\ ((Znth v seen_l 0) = 1)) -> exists (k : Z), (((0 <= k) /\ (k < n)) /\ ((Znth k left 0) = v))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < j)) -> ((Znth (Znth k right 0) seen_l 0) = 0)) ”
  &&  “ ((Znth (Znth j right 0) seen_l 0) <> 0) ”
  &&  (((b + (j * sizeof(INT)))) # Int  |-> (Znth j right 0))
  **  (IntArray.missing_i b j 0 m right )
  **  (CharArray.full ( &( "seen" ) ) 1001 seen_l )
  **  (IntArray.full a n left )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.

End VC_Correct.
