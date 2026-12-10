From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P070_886D_restoration_of_string_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([i32;  *  * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (g: (@list (@list Z))),
ALL (rows: (@list (@list Z))),
HoareFun ([i32;  *  * i8;  * i8], i32)%ctype
  (fun '((_ as n), ((_ as words), (_ as out))) =>
  (“ (Pre g ) ”
  &&  “ (1 <= ((@Zlength (@list Z)) (g))) ”
  &&  “ (((@Zlength (@list Z)) (g)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) -> ((0 < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))) <= 100000))) ”
  &&  “ forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )))
  (fun '((_ as n), ((_ as words), (_ as out))) retval =>
(orp
  (EX (result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec g ((@Some (@list Z)) (result)) ) ”
  &&  “ (((@Zlength Z) (result)) < 64) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out (((@Zlength Z) (result)) + 1 ) ((@app Z) (result) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (result)) + 1 ) 64 ))
  (EX (written: Z)  (partial: (@list Z)) ,
  “ (retval = 0) ”
  &&  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 26) ”
  &&  “ (((@Zlength Z) (partial)) = written) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out written partial )
  **  (CharArray.undef_seg out written 64 ))))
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
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z)  (PreH1 : (Pre g )) (PreH2 : (1 <= ((@Zlength (@list Z)) (g)))) (PreH3 : (((@Zlength (@list Z)) (g)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) -> ((0 < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))) <= 100000)))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0)) <= 122)))) (PreH6 : (n = ((@Zlength (@list Z)) (g)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (g) ((@nil Z))))) < INT_MAX)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ( &( "used" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  (IntArray.undef_full ( &( "prev" ) ) 26 )
  **  (IntArray.undef_full ( &( "next" ) ) 26 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (Pre g )) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= i)) (PreH9 : (i <= 26)) (PreH10 : (((@Zlength Z) (next_prefix)) = i)) (PreH11 : (((@Zlength Z) (prev_prefix)) = i)) (PreH12 : (InitState next_prefix prev_prefix used_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 i prev_prefix )
  **  (IntArray.undef_seg ( &( "prev" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition solver_safety_wit_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 i prev_prefix )
  **  (IntArray.undef_seg ( &( "prev" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 i prev_prefix )
  **  (IntArray.undef_seg ( &( "prev" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (IntArray.seg ( &( "prev" ) ) 0 (i + 1 ) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_6 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (IntArray.seg ( &( "prev" ) ) 0 (i + 1 ) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (IntArray.seg ( &( "next" ) ) 0 (i + 1 ) ((@app Z) (next_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "next" ) ) (i + 1 ) 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 (i + 1 ) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (IntArray.seg ( &( "next" ) ) 0 (i + 1 ) ((@app Z) (next_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "next" ) ) (i + 1 ) 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 (i + 1 ) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 i prev_prefix )
  **  (IntArray.undef_seg ( &( "prev" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_10 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (row_ptr: Z) (z: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Z) (next_l)) = 26)) (PreH10 : (((@Zlength Z) (prev_l)) = 26)) (PreH11 : (((@Zlength Z) (used_l)) = 26)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l )),
  ((( &( "last" ) )) # Int  |->_)
  **  (IntArray.full ( &( "seen" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (CharPtrArray2.missing_i words n z row_ptr rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_11 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (row_ptr: Z) (z: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Z) (next_l)) = 26)) (PreH10 : (((@Zlength Z) (prev_l)) = 26)) (PreH11 : (((@Zlength Z) (used_l)) = 26)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l )),
  ((( &( "last" ) )) # Int  |->_)
  **  (IntArray.full ( &( "seen" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (CharPtrArray2.missing_i words n z row_ptr rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (row_ptr: Z) (z: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Z) (next_l)) = 26)) (PreH10 : (((@Zlength Z) (prev_l)) = 26)) (PreH11 : (((@Zlength Z) (used_l)) = 26)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "last" ) )) # Int  |-> (-1))
  **  (IntArray.full ( &( "seen" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (CharPtrArray2.missing_i words n z row_ptr rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
).

Definition solver_safety_wit_13_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
.

Definition solver_safety_wit_13_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ ((INT_MIN) <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
.

Definition solver_safety_wit_14 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_15 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH31 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) <> 0)),
  (IntArray.full ( &( "seen" ) ) 26 seen_l )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_17 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH31 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 seen_l )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH31 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (last >= 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : ((Znth last next_l 0) >= 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth last next_l 0) < 0)) (PreH2 : (last >= 0)) (PreH3 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH5 : (last <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (z <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (last >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (z >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (n = ((@Zlength (@list Z)) (g)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (((@Zlength (@list Z)) (rows)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH18 : (0 <= z)) (PreH19 : (z < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH22 : ((-1) <= last)) (PreH23 : (last < 26)) (PreH24 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH25 : (((@Zlength Z) (next_l)) = 26)) (PreH26 : (((@Zlength Z) (prev_l)) = 26)) (PreH27 : (((@Zlength Z) (used_l)) = 26)) (PreH28 : (((@Zlength Z) (seen_l)) = 26)) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH31 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH32 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH33 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth last next_l 0) <> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : ((Znth last next_l 0) >= 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) <> last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_24 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) <> last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_25 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition solver_safety_wit_25_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_25_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_26 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_27 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition solver_safety_wit_27_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_27_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition solver_safety_wit_29_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_29_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_30 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_31 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition solver_safety_wit_31_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_31_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_32 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition solver_safety_wit_33_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_33_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : ((-1) <= last)) (PreH10 : (last < 26)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (seen_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g (z + 1 ) next_l prev_l used_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ ((z + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : ((-1) <= last)) (PreH10 : (last < 26)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (seen_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g (z + 1 ) next_l prev_l used_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  ((( &( "len" ) )) # Int  |->_)
  **  (IntArray.full ( &( "visited" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_38 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  (IntArray.full ( &( "visited" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_39 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= start)) (PreH6 : (start <= 26)) (PreH7 : (0 <= len)) (PreH8 : (len <= 26)) (PreH9 : (((@Zlength Z) (output_l)) = len)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : (((@Zlength Z) (visited_l)) = 26)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH16 : (GraphBuildState g n next_l prev_l used_l )) (PreH17 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition solver_safety_wit_40 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start used_l 0) <> 0)) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_41 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_42 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_43 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((97 + c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (97 + c )) ”
.

Definition solver_safety_wit_44 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_45 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (CharArray.seg out 0 (len + 1 ) ((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ ((len + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (len + 1 )) ”
.

Definition solver_safety_wit_46 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (CharArray.seg out 0 (len + 1 ) ((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_47 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l )) (PreH17 : (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition solver_safety_wit_48 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l )) (PreH17 : (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_49 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start used_l 0) = 0)) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition solver_safety_wit_50 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start used_l 0) = 0)) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_51 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start prev_l 0) >= 0)) (PreH2 : ((Znth start used_l 0) <> 0)) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= start)) (PreH9 : (start <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition solver_safety_wit_52 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start prev_l 0) >= 0)) (PreH2 : ((Znth start used_l 0) <> 0)) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= start)) (PreH9 : (start <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_53 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_54 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= c)) (PreH6 : (c <= 26)) (PreH7 : (0 <= len)) (PreH8 : (len <= 26)) (PreH9 : (((@Zlength Z) (output_l)) = len)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : (((@Zlength Z) (visited_l)) = 26)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH16 : (GraphBuildState g n next_l prev_l used_l )) (PreH17 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH18 : (CoverageScanState used_l visited_l c )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (26 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 26) ”
.

Definition solver_safety_wit_55 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : ((Znth c used_l 0) <> 0)) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH21 : (CoverageScanState used_l visited_l c )),
  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_56 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c used_l 0) = 0)) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH20 : (CoverageScanState used_l visited_l c )),
  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c used_l 0) = 0)) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH20 : (CoverageScanState used_l visited_l c )),
  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_58 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) <> 0)) (PreH2 : ((Znth c used_l 0) <> 0)) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH21 : (CoverageScanState used_l visited_l c )),
  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_59 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) <> 0)) (PreH2 : ((Znth c used_l 0) <> 0)) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH21 : (CoverageScanState used_l visited_l c )),
  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_60 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Z) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_61 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Z) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l )),
  (CharArray.seg out 0 (len + 1 ) ((@app Z) (output_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z)  (PreH1 : (Pre g )) (PreH2 : (1 <= ((@Zlength (@list Z)) (g)))) (PreH3 : (((@Zlength (@list Z)) (g)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) -> ((0 < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))) <= 100000)))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0)) <= 122)))) (PreH6 : (n = ((@Zlength (@list Z)) (g)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (g) ((@nil Z))))) < INT_MAX)))),
  (IntArray.full ( &( "used" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  (IntArray.undef_full ( &( "prev" ) ) 26 )
  **  (IntArray.undef_full ( &( "next" ) ) 26 )
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
|--
  EX (next_prefix: (@list Z))  (prev_prefix: (@list Z))  (used_l: (@list Z)) ,
  “ (Pre g ) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (((@Zlength Z) (next_prefix)) = 0) ”
  &&  “ (((@Zlength Z) (prev_prefix)) = 0) ”
  &&  “ (InitState next_prefix prev_prefix used_l ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 0 next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) 0 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 0 prev_prefix )
  **  (IntArray.undef_seg ( &( "prev" ) ) 0 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z)  (PreH1 : (Pre g )) (PreH2 : (1 <= ((@Zlength (@list Z)) (g)))) (PreH3 : (((@Zlength (@list Z)) (g)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) -> ((0 < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))) <= 100000)))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0)) <= 122)))) (PreH6 : (n = ((@Zlength (@list Z)) (g)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (g) ((@nil Z))))) < INT_MAX)))),
  TT && emp 
|--
  “ (InitState (@nil Z) (@nil Z) ((@repeat_Z Z) (0) (26)) ) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z)  (PreH1 : (Pre g )) (PreH2 : (1 <= ((@Zlength (@list Z)) (g)))) (PreH3 : (((@Zlength (@list Z)) (g)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) -> ((0 < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))) <= 100000)))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0)) <= 122)))) (PreH6 : (n = ((@Zlength (@list Z)) (g)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (g) ((@nil Z))))) < INT_MAX)))),
  (InitState (@nil Z) (@nil Z) ((@repeat_Z Z) (0) (26)) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z)  (PreH1 : (Pre g )) (PreH2 : (1 <= ((@Zlength (@list Z)) (g)))) (PreH3 : (((@Zlength (@list Z)) (g)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) -> ((0 < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))) <= 100000)))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0)) <= 122)))) (PreH6 : (n = ((@Zlength (@list Z)) (g)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (g) ((@nil Z))))) < INT_MAX)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z)  (PreH1 : (Pre g )) (PreH2 : (1 <= ((@Zlength (@list Z)) (g)))) (PreH3 : (((@Zlength (@list Z)) (g)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) -> ((0 < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))) <= 100000)))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0)) <= 122)))) (PreH6 : (n = ((@Zlength (@list Z)) (g)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (g) ((@nil Z))))) < INT_MAX)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z)  (PreH1 : (Pre g )) (PreH2 : (1 <= ((@Zlength (@list Z)) (g)))) (PreH3 : (((@Zlength (@list Z)) (g)) <= 100000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) -> ((0 < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))) <= 100000)))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (g)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (g) ((@nil Z)))) (0)) <= 122)))) (PreH6 : (n = ((@Zlength (@list Z)) (g)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (g) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (g) ((@nil Z))))) < INT_MAX)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))
.

Definition solver_entail_wit_2 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (IntArray.seg ( &( "next" ) ) 0 (i + 1 ) ((@app Z) (next_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "next" ) ) (i + 1 ) 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 (i + 1 ) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  EX (next_prefix_2: (@list Z))  (prev_prefix_2: (@list Z))  (used_l_2: (@list Z)) ,
  “ (Pre g ) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 26) ”
  &&  “ (((@Zlength Z) (next_prefix_2)) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (prev_prefix_2)) = (i + 1 )) ”
  &&  “ (InitState next_prefix_2 prev_prefix_2 used_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 (i + 1 ) next_prefix_2 )
  **  (IntArray.undef_seg ( &( "next" ) ) (i + 1 ) 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 (i + 1 ) prev_prefix_2 )
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  TT && emp 
|--
  “ (InitState ((@app Z) (next_prefix) (((@cons Z) ((-1)) ((@nil Z))))) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) used_l ) ”
  &&  “ (((@Zlength Z) (((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))))) = (i + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (next_prefix) (((@cons Z) ((-1)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (InitState ((@app Z) (next_prefix) (((@cons Z) ((-1)) ((@nil Z))))) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) used_l )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (((@Zlength Z) (((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (((@Zlength Z) (((@app Z) (next_prefix) (((@cons Z) ((-1)) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_3 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 i prev_prefix )
  **  (IntArray.undef_seg ( &( "prev" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  EX (next_l: (@list Z))  (prev_l: (@list Z))  (used_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g 0 next_l prev_l used_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  TT && emp 
|--
  “ (GraphBuildState g 0 next_prefix prev_prefix used_l ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_prefix) ((-1)))) /\ (((@Znth Z) (k) (prev_prefix) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_prefix) ((-1)))) /\ (((@Znth Z) (k) (next_prefix) ((-1))) < 26))) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (GraphBuildState g 0 next_prefix prev_prefix used_l )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_prefix) ((-1)))) /\ (((@Znth Z) (k) (prev_prefix) ((-1))) < 26)))
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_prefix) ((-1)))) /\ (((@Znth Z) (k) (next_prefix) ((-1))) < 26)))
.

Definition solver_entail_wit_3_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i >= 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (((@Zlength Z) (used_l)) = 26)
.

Definition solver_entail_wit_4 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z < n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (row_ptr: Z) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g z next_l_2 prev_l_2 used_l_2 ) ”
  &&  (CharPtrArray2.missing_i words n z row_ptr rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (z < n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  (CharArray.full row_ptr ((@Zlength Z) ((Znth z rows inhabitant))) (Znth z rows inhabitant) )
|--
  (CharArray.full row_ptr (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
).

Definition solver_entail_wit_4_split_goal_spatial :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (z < n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  (CharArray.full row_ptr ((@Zlength Z) ((Znth z rows inhabitant))) (Znth z rows inhabitant) )
|--
  (CharArray.full row_ptr (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
.

Definition solver_entail_wit_5 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (row_ptr: Z) (z: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Z) (next_l)) = 26)) (PreH10 : (((@Zlength Z) (prev_l)) = 26)) (PreH11 : (((@Zlength Z) (used_l)) = 26)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l )),
  (IntArray.full ( &( "seen" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  (CharPtrArray2.missing_i words n z row_ptr rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (seen_l: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (WordScanState g z 0 next_l_2 prev_l_2 used_l_2 seen_l (-1) ) ”
  &&  (CharPtrArray2.missing_i words n z row_ptr rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Z) (next_l)) = 26)) (PreH10 : (((@Zlength Z) (prev_l)) = 26)) (PreH11 : (((@Zlength Z) (used_l)) = 26)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l )),
  TT && emp 
|--
  “ (WordScanState g z 0 next_l prev_l used_l ((@repeat_Z Z) (0) (26)) (-1) ) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (26)))) = 26) ”
  &&  “ (0 <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Z) (next_l)) = 26)) (PreH10 : (((@Zlength Z) (prev_l)) = 26)) (PreH11 : (((@Zlength Z) (used_l)) = 26)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l )),
  (WordScanState g z 0 next_l prev_l used_l ((@repeat_Z Z) (0) (26)) (-1) )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Z) (next_l)) = 26)) (PreH10 : (((@Zlength Z) (prev_l)) = 26)) (PreH11 : (((@Zlength Z) (used_l)) = 26)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l )),
  (((@Zlength Z) (((@repeat_Z Z) (0) (26)))) = 26)
.

Definition solver_entail_wit_5_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : (((@Zlength Z) (next_l)) = 26)) (PreH10 : (((@Zlength Z) (prev_l)) = 26)) (PreH11 : (((@Zlength Z) (used_l)) = 26)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH14 : (GraphBuildState g z next_l prev_l used_l )),
  (0 <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))
.

Definition solver_entail_wit_6 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  ((( &( "c" ) )) # Int  |-> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "s" ) )) # Ptr  |-> saved_s)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : (last <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) <= INT_MAX)) (PreH6 : (last >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (z >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  TT && emp 
|--
  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : (last <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) <= INT_MAX)) (PreH6 : (last >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (z >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : (last <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (z <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) <= INT_MAX)) (PreH6 : (last >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (z >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))
.

Definition solver_entail_wit_7_1 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (seen_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (WordScanState g z (i + 1 ) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  TT && emp 
|--
  “ (WordScanState g z (i + 1 ) ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1))) < 26))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)))) = 26) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (WordScanState g z (i + 1 ) ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) )
.

Definition solver_entail_wit_7_1_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1))) < 26)))
.

Definition solver_entail_wit_7_1_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1))) < 26)))
.

Definition solver_entail_wit_7_1_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26)
.

Definition solver_entail_wit_7_1_split_goal_5 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26)
.

Definition solver_entail_wit_7_1_split_goal_6 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)))) = 26)
.

Definition solver_entail_wit_7_1_split_goal_7 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)))) = 26)
.

Definition solver_entail_wit_7_1_split_goal_8 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))
.

Definition solver_entail_wit_7_2 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (seen_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (WordScanState g z (i + 1 ) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  TT && emp 
|--
  “ (WordScanState g z (i + 1 ) ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1))) < 26))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)))) = 26) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (WordScanState g z (i + 1 ) ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) )
.

Definition solver_entail_wit_7_2_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1))) < 26)))
.

Definition solver_entail_wit_7_2_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1))) < 26)))
.

Definition solver_entail_wit_7_2_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26)
.

Definition solver_entail_wit_7_2_split_goal_5 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26)
.

Definition solver_entail_wit_7_2_split_goal_6 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)))) = 26)
.

Definition solver_entail_wit_7_2_split_goal_7 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)))) = 26)
.

Definition solver_entail_wit_7_2_split_goal_8 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))
.

Definition solver_entail_wit_7_3 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (seen_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (WordScanState g z (i + 1 ) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  TT && emp 
|--
  “ (WordScanState g z (i + 1 ) ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1))) < 26))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)))) = 26) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  emp
).

Definition solver_entail_wit_7_3_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (WordScanState g z (i + 1 ) ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) )
.

Definition solver_entail_wit_7_3_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1))) < 26)))
.

Definition solver_entail_wit_7_3_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1))) < 26)))
.

Definition solver_entail_wit_7_3_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26)
.

Definition solver_entail_wit_7_3_split_goal_5 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26)
.

Definition solver_entail_wit_7_3_split_goal_6 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)))) = 26)
.

Definition solver_entail_wit_7_3_split_goal_7 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)))) = 26)
.

Definition solver_entail_wit_7_3_split_goal_8 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))
.

Definition solver_entail_wit_7_4 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (seen_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (WordScanState g z (i + 1 ) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  TT && emp 
|--
  “ (WordScanState g z (i + 1 ) ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1))) < 26))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)))) = 26) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  emp
).

Definition solver_entail_wit_7_4_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (WordScanState g z (i + 1 ) ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) )
.

Definition solver_entail_wit_7_4_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l))) ((-1))) < 26)))
.

Definition solver_entail_wit_7_4_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1)))) /\ (((@Znth Z) (k) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l))) ((-1))) < 26)))
.

Definition solver_entail_wit_7_4_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26)
.

Definition solver_entail_wit_7_4_split_goal_5 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26)
.

Definition solver_entail_wit_7_4_split_goal_6 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (last) (prev_l)))) = 26)
.

Definition solver_entail_wit_7_4_split_goal_7 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)))) = 26)
.

Definition solver_entail_wit_7_4_split_goal_8 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))
.

Definition solver_entail_wit_7_5 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (seen_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (WordScanState g z (i + 1 ) next_l_2 prev_l_2 used_l_2 seen_l_2 ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  TT && emp 
|--
  “ (WordScanState g z (i + 1 ) next_l prev_l ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  emp
).

Definition solver_entail_wit_7_5_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (WordScanState g z (i + 1 ) next_l prev_l ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) )
.

Definition solver_entail_wit_7_5_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)))) = 26)
.

Definition solver_entail_wit_7_5_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)))) = 26)
.

Definition solver_entail_wit_7_5_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (i: Z) (last: Z)  (PreH1 : (last < 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  ((i + 1 ) <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))
.

Definition solver_entail_wit_8 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (seen_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g (z + 1 ) next_l_2 prev_l_2 used_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l_2 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
|--
  “ (GraphBuildState g (z + 1 ) next_l prev_l used_l ) ”
  &&  (CharPtrArray2.full words n rows )
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
|--
  “ (GraphBuildState g (z + 1 ) next_l prev_l used_l ) ”
.

Definition solver_entail_wit_8_split_goal_spatial :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
|--
  (CharPtrArray2.full words n rows )
.

Definition solver_entail_wit_9 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (z: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH7 : (0 <= z)) (PreH8 : (z < n)) (PreH9 : ((-1) <= last)) (PreH10 : (last < 26)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (seen_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g (z + 1 ) next_l prev_l used_l )),
  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (0 <= (z + 1 )) ”
  &&  “ ((z + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g (z + 1 ) next_l_2 prev_l_2 used_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
.

Definition solver_entail_wit_10 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  (IntArray.full ( &( "visited" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l: (@list Z))  (output_l: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = 0) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 0 visited_l output_l ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 0 output_l )
  **  (CharArray.undef_seg out 0 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l 0 ((@repeat_Z Z) (0) (26)) (@nil Z) ) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (26)))) = 26) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_10_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  (TraversalState next_l prev_l used_l 0 ((@repeat_Z Z) (0) (26)) (@nil Z) )
.

Definition solver_entail_wit_10_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  (GraphBuildState g n next_l prev_l used_l )
.

Definition solver_entail_wit_10_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  (((@Zlength Z) (((@repeat_Z Z) (0) (26)))) = 26)
.

Definition solver_entail_wit_10_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (z: Z)  (PreH1 : (z >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH7 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH8 : (0 <= z)) (PreH9 : (z <= n)) (PreH10 : (((@Zlength Z) (next_l)) = 26)) (PreH11 : (((@Zlength Z) (prev_l)) = 26)) (PreH12 : (((@Zlength Z) (used_l)) = 26)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH15 : (GraphBuildState g z next_l prev_l used_l )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_11 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start prev_l 0) < 0)) (PreH2 : ((Znth start used_l 0) <> 0)) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= start)) (PreH9 : (start <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < 26) ”
  &&  “ ((-1) <= start) ”
  &&  “ (start < 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (PathScanState next_l_2 prev_l_2 used_l_2 start start visited_l_2 output_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start prev_l 0) < 0)) (PreH2 : ((Znth start used_l 0) <> 0)) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= start)) (PreH9 : (start <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  TT && emp 
|--
  “ (PathScanState next_l prev_l used_l start start visited_l output_l ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start prev_l 0) < 0)) (PreH2 : ((Znth start used_l 0) <> 0)) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= start)) (PreH9 : (start <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (PathScanState next_l prev_l used_l start start visited_l output_l )
.

Definition solver_entail_wit_12 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (CharArray.seg out 0 (len + 1 ) ((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < 26) ”
  &&  “ ((-1) <= (Znth c next_l 0)) ”
  &&  “ ((Znth c next_l 0) < 26) ”
  &&  “ (0 <= (len + 1 )) ”
  &&  “ ((len + 1 ) <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = (len + 1 )) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (PathScanState next_l_2 prev_l_2 used_l_2 start (Znth c next_l 0) visited_l_2 output_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 (len + 1 ) output_l_2 )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  TT && emp 
|--
  “ (PathScanState next_l prev_l used_l start (Znth c next_l 0) ((@replace_Znth Z) (c) (1) (visited_l)) ((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (c) (1) (visited_l)))) = 26) ”
  &&  “ (((@Zlength Z) (((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))))) = (len + 1 )) ”
  &&  “ ((len + 1 ) <= 26) ”
  &&  “ ((Znth c next_l 0) < 26) ”
  &&  “ ((-1) <= (Znth c next_l 0)) ”
  &&  emp
).

Definition solver_entail_wit_12_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (PathScanState next_l prev_l used_l start (Znth c next_l 0) ((@replace_Znth Z) (c) (1) (visited_l)) ((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))) )
.

Definition solver_entail_wit_12_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (((@Zlength Z) (((@replace_Znth Z) (c) (1) (visited_l)))) = 26)
.

Definition solver_entail_wit_12_split_goal_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (((@Zlength Z) (((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))))) = (len + 1 ))
.

Definition solver_entail_wit_12_split_goal_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  ((len + 1 ) <= 26)
.

Definition solver_entail_wit_12_split_goal_5 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  ((Znth c next_l 0) < 26)
.

Definition solver_entail_wit_12_split_goal_6 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  ((-1) <= (Znth c next_l 0))
.

Definition solver_entail_wit_13_1 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (c < 0)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start < 26)) (PreH8 : ((-1) <= c)) (PreH9 : (c < 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < 26) ”
  &&  “ ((-1) <= c) ”
  &&  “ (c < 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1 ) visited_l_2 output_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (c < 0)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start < 26)) (PreH8 : ((-1) <= c)) (PreH9 : (c < 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l ) ”
  &&  emp
).

Definition solver_entail_wit_13_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (c < 0)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start < 26)) (PreH8 : ((-1) <= c)) (PreH9 : (c < 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )
.

Definition solver_entail_wit_13_2 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) <> 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < 26) ”
  &&  “ ((-1) <= c) ”
  &&  “ (c < 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1 ) visited_l_2 output_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) <> 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l ) ”
  &&  emp
).

Definition solver_entail_wit_13_2_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) <> 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )
.

Definition solver_entail_wit_14_1 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l )) (PreH17 : (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1 ) visited_l_2 output_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l )) (PreH17 : (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  emp
).

Definition solver_entail_wit_14_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l )) (PreH17 : (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))
.

Definition solver_entail_wit_14_1_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= start)) (PreH6 : (start < 26)) (PreH7 : ((-1) <= c)) (PreH8 : (c < 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : (GraphBuildState g n next_l prev_l used_l )) (PreH17 : (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )),
  forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))
.

Definition solver_entail_wit_14_2 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start used_l 0) = 0)) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1 ) visited_l_2 output_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start used_l 0) = 0)) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l ) ”
  &&  emp
).

Definition solver_entail_wit_14_2_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start used_l 0) = 0)) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )
.

Definition solver_entail_wit_14_3 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start prev_l 0) >= 0)) (PreH2 : ((Znth start used_l 0) <> 0)) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= start)) (PreH9 : (start <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 (start + 1 ) visited_l_2 output_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start prev_l 0) >= 0)) (PreH2 : ((Znth start used_l 0) <> 0)) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= start)) (PreH9 : (start <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  TT && emp 
|--
  “ (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l ) ”
  &&  emp
).

Definition solver_entail_wit_14_3_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start prev_l 0) >= 0)) (PreH2 : ((Znth start used_l 0) <> 0)) (PreH3 : (start < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= start)) (PreH9 : (start <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (TraversalState next_l prev_l used_l (start + 1 ) visited_l output_l )
.

Definition solver_entail_wit_15 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2 ) ”
  &&  “ (CoverageScanState used_l_2 visited_l_2 0 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l 0 ) ”
  &&  “ (TraversalState next_l prev_l used_l 26 visited_l output_l ) ”
  &&  emp
).

Definition solver_entail_wit_15_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (CoverageScanState used_l visited_l 0 )
.

Definition solver_entail_wit_15_split_goal_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : (start >= 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (TraversalState next_l prev_l used_l 26 visited_l output_l )
.

Definition solver_entail_wit_16 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : (c >= 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH19 : (CoverageScanState used_l visited_l c )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (SuccessfulTraversal g next_l_2 prev_l_2 used_l_2 visited_l_2 output_l_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : (c >= 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH19 : (CoverageScanState used_l visited_l c )),
  TT && emp 
|--
  “ (SuccessfulTraversal g next_l prev_l used_l visited_l output_l ) ”
  &&  emp
).

Definition solver_entail_wit_16_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : (c >= 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH19 : (CoverageScanState used_l visited_l c )),
  (SuccessfulTraversal g next_l prev_l used_l visited_l output_l )
.

Definition solver_entail_wit_17_1 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c used_l 0) = 0)) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH20 : (CoverageScanState used_l visited_l c )),
  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2 ) ”
  &&  “ (CoverageScanState used_l_2 visited_l_2 (c + 1 ) ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c used_l 0) = 0)) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH20 : (CoverageScanState used_l visited_l c )),
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l (c + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_17_1_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c used_l 0) = 0)) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH20 : (CoverageScanState used_l visited_l c )),
  (CoverageScanState used_l visited_l (c + 1 ) )
.

Definition solver_entail_wit_17_2 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) <> 0)) (PreH2 : ((Znth c used_l 0) <> 0)) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH21 : (CoverageScanState used_l visited_l c )),
  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (next_l_2: (@list Z))  (prev_l_2: (@list Z))  (used_l_2: (@list Z))  (visited_l_2: (@list Z))  (output_l_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l_2)) = len) ”
  &&  “ (((@Zlength Z) (next_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (used_l_2)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l_2)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l_2) ((-1)))) /\ (((@Znth Z) (k) (next_l_2) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l_2) ((-1)))) /\ (((@Znth Z) (k) (prev_l_2) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l_2 prev_l_2 used_l_2 ) ”
  &&  “ (TraversalState next_l_2 prev_l_2 used_l_2 26 visited_l_2 output_l_2 ) ”
  &&  “ (CoverageScanState used_l_2 visited_l_2 (c + 1 ) ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l_2 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l_2 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l_2 )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l_2 )
  **  (CharArray.seg out 0 len output_l_2 )
  **  (CharArray.undef_seg out len 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) <> 0)) (PreH2 : ((Znth c used_l 0) <> 0)) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH21 : (CoverageScanState used_l visited_l c )),
  TT && emp 
|--
  “ (CoverageScanState used_l visited_l (c + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_17_2_split_goal_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) <> 0)) (PreH2 : ((Znth c used_l 0) <> 0)) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH21 : (CoverageScanState used_l visited_l c )),
  (CoverageScanState used_l visited_l (c + 1 ) )
.

Definition solver_return_wit_1 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Z) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l )),
  (CharArray.seg out 0 (len + 1 ) ((@app Z) (output_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  (CharPtrArray2.full words n rows )
|--
  EX (result: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (Spec g ((@Some (@list Z)) (result)) ) ”
  &&  “ (((@Zlength Z) (result)) < 64) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out (((@Zlength Z) (result)) + 1 ) ((@app Z) (result) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (result)) + 1 ) 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Z) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l )),
  (CharArray.seg out 0 (len + 1 ) ((@app Z) (output_l) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
|--
  EX (result: (@list Z)) ,
  “ (Spec g ((@Some (@list Z)) (result)) ) ”
  &&  “ (((@Zlength Z) (result)) < 64) ”
  &&  (CharArray.full out (((@Zlength Z) (result)) + 1 ) ((@app Z) (result) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (result)) + 1 ) 64 )
).

Definition solver_return_wit_2 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : ((Znth c used_l 0) <> 0)) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH21 : (CoverageScanState used_l visited_l c )),
  (CharPtrArray2.full words n rows )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (written: Z)  (partial: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 26) ”
  &&  “ (((@Zlength Z) (partial)) = written) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out written partial )
  **  (CharArray.undef_seg out written 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : ((Znth c used_l 0) <> 0)) (PreH3 : (c < 26)) (PreH4 : (n = ((@Zlength (@list Z)) (g)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c <= 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH21 : (CoverageScanState used_l visited_l c )),
  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  EX (partial: (@list Z)) ,
  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= ((@Zlength Z) (partial))) ”
  &&  “ (((@Zlength Z) (partial)) <= 26) ”
  &&  (CharArray.full out ((@Zlength Z) (partial)) partial )
  **  (CharArray.undef_seg out ((@Zlength Z) (partial)) 64 )
).

Definition solver_return_wit_3 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth last next_l 0) <> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : ((Znth last next_l 0) >= 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (written: Z)  (partial: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 26) ”
  &&  “ (((@Zlength Z) (partial)) = written) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out written partial )
  **  (CharArray.undef_seg out written 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth last next_l 0) <> ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : ((Znth last next_l 0) >= 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (partial: (@list Z)) ,
  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= ((@Zlength Z) (partial))) ”
  &&  “ (((@Zlength Z) (partial)) <= 26) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out ((@Zlength Z) (partial)) partial )
  **  (CharArray.undef_seg out ((@Zlength Z) (partial)) 64 )
).

Definition solver_return_wit_4 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) <> last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (written: Z)  (partial: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 26) ”
  &&  “ (((@Zlength Z) (partial)) = written) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out written partial )
  **  (CharArray.undef_seg out written 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) <> last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (partial: (@list Z)) ,
  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= ((@Zlength Z) (partial))) ”
  &&  “ (((@Zlength Z) (partial)) <= 26) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out ((@Zlength Z) (partial)) partial )
  **  (CharArray.undef_seg out ((@Zlength Z) (partial)) 64 )
).

Definition solver_return_wit_5 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) <> last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (written: Z)  (partial: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 26) ”
  &&  “ (((@Zlength Z) (partial)) = written) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out written partial )
  **  (CharArray.undef_seg out written 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) <> last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (partial: (@list Z)) ,
  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= ((@Zlength Z) (partial))) ”
  &&  “ (((@Zlength Z) (partial)) <= 26) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out ((@Zlength Z) (partial)) partial )
  **  (CharArray.undef_seg out ((@Zlength Z) (partial)) 64 )
).

Definition solver_return_wit_6 :=
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH31 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (written: Z)  (partial: (@list Z)) ,
  “ (0 = 0) ”
  &&  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= written) ”
  &&  “ (written <= 26) ”
  &&  “ (((@Zlength Z) (partial)) = written) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out written partial )
  **  (CharArray.undef_seg out written 64 )
) \/
(
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH31 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  EX (partial: (@list Z)) ,
  “ (Spec g (@None (@list Z)) ) ”
  &&  “ (0 <= ((@Zlength Z) (partial))) ”
  &&  “ (((@Zlength Z) (partial)) <= 26) ”
  &&  (CharPtrArray2.full words n rows )
  **  (CharArray.full out ((@Zlength Z) (partial)) partial )
  **  (CharArray.undef_seg out ((@Zlength Z) (partial)) 64 )
).

Definition solver_partial_solve_wit_1 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 i prev_prefix )
  **  (IntArray.undef_seg ( &( "prev" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (i < 26) ”
  &&  “ (Pre g ) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (((@Zlength Z) (next_prefix)) = i) ”
  &&  “ (((@Zlength Z) (prev_prefix)) = i) ”
  &&  “ (InitState next_prefix prev_prefix used_l ) ”
  &&  (((( &( "prev" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 i prev_prefix )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
.

Definition solver_partial_solve_wit_2 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_prefix: (@list Z)) (prev_prefix: (@list Z)) (used_l: (@list Z)) (i: Z)  (PreH1 : (i < 26)) (PreH2 : (Pre g )) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH8 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH9 : (0 <= i)) (PreH10 : (i <= 26)) (PreH11 : (((@Zlength Z) (next_prefix)) = i)) (PreH12 : (((@Zlength Z) (prev_prefix)) = i)) (PreH13 : (InitState next_prefix prev_prefix used_l )),
  (IntArray.seg ( &( "prev" ) ) 0 (i + 1 ) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.undef_seg ( &( "next" ) ) i 26 )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ (i < 26) ”
  &&  “ (Pre g ) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 26) ”
  &&  “ (((@Zlength Z) (next_prefix)) = i) ”
  &&  “ (((@Zlength Z) (prev_prefix)) = i) ”
  &&  “ (InitState next_prefix prev_prefix used_l ) ”
  &&  (((( &( "next" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "next" ) ) (i + 1 ) 26 )
  **  (IntArray.seg ( &( "prev" ) ) 0 (i + 1 ) ((@app Z) (prev_prefix) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "prev" ) ) (i + 1 ) 26 )
  **  (CharPtrArray2.full words n rows )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.seg ( &( "next" ) ) 0 i next_prefix )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
.

Definition solver_partial_solve_wit_3 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )),
  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  (((saved_s + (i * sizeof(CHAR)))) # Char  |-> (Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0))
  **  (CharArray.missing_i saved_s i 0 (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
.

Definition solver_partial_solve_wit_4 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH6 : (0 <= z)) (PreH7 : (z < n)) (PreH8 : (0 <= i)) (PreH9 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH10 : ((-1) <= last)) (PreH11 : (last < 26)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (seen_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH20 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  (((saved_s + (i * sizeof(CHAR)))) # Char  |-> (Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0))
  **  (CharArray.missing_i saved_s i 0 (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
.

Definition solver_partial_solve_wit_5 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "used" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "used" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 used_l )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
.

Definition solver_partial_solve_wit_6 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 seen_l )
|--
  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "seen" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0))
  **  (IntArray.missing_i ( &( "seen" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 seen_l )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
.

Definition solver_partial_solve_wit_7 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH3 : (last <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (z <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (last >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (z >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (n = ((@Zlength (@list Z)) (g)))) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (((@Zlength (@list Z)) (rows)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH16 : (0 <= z)) (PreH17 : (z < n)) (PreH18 : (0 <= i)) (PreH19 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH20 : ((-1) <= last)) (PreH21 : (last < 26)) (PreH22 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH23 : (((@Zlength Z) (next_l)) = 26)) (PreH24 : (((@Zlength Z) (prev_l)) = 26)) (PreH25 : (((@Zlength Z) (used_l)) = 26)) (PreH26 : (((@Zlength Z) (seen_l)) = 26)) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH29 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH30 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH31 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 seen_l )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "seen" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "seen" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 seen_l )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
.

Definition solver_partial_solve_wit_8 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : (last >= 0)) (PreH2 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH4 : (last <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (z <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (last >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (z >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (n = ((@Zlength (@list Z)) (g)))) (PreH13 : (1 <= n)) (PreH14 : (n <= 100000)) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= z)) (PreH18 : (z < n)) (PreH19 : (0 <= i)) (PreH20 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH21 : ((-1) <= last)) (PreH22 : (last < 26)) (PreH23 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH24 : (((@Zlength Z) (next_l)) = 26)) (PreH25 : (((@Zlength Z) (prev_l)) = 26)) (PreH26 : (((@Zlength Z) (used_l)) = 26)) (PreH27 : (((@Zlength Z) (seen_l)) = 26)) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH30 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH31 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH32 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int  |-> (Znth last next_l 0))
  **  (IntArray.missing_i ( &( "next" ) ) last 0 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
.

Definition solver_partial_solve_wit_9 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth last next_l 0) >= 0)) (PreH2 : (last >= 0)) (PreH3 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH5 : (last <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (z <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (last >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (z >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (n = ((@Zlength (@list Z)) (g)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (((@Zlength (@list Z)) (rows)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH18 : (0 <= z)) (PreH19 : (z < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH22 : ((-1) <= last)) (PreH23 : (last < 26)) (PreH24 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH25 : (((@Zlength Z) (next_l)) = 26)) (PreH26 : (((@Zlength Z) (prev_l)) = 26)) (PreH27 : (((@Zlength Z) (used_l)) = 26)) (PreH28 : (((@Zlength Z) (seen_l)) = 26)) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH31 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH32 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH33 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ ((Znth last next_l 0) >= 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int  |-> (Znth last next_l 0))
  **  (IntArray.missing_i ( &( "next" ) ) last 0 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
.

Definition solver_partial_solve_wit_10 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH2 : ((Znth last next_l 0) >= 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ ((Znth last next_l 0) >= 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "prev" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0))
  **  (IntArray.missing_i ( &( "prev" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_11 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth last next_l 0) < 0)) (PreH2 : (last >= 0)) (PreH3 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH5 : (last <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (z <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (last >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (z >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (n = ((@Zlength (@list Z)) (g)))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (((@Zlength (@list Z)) (rows)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH18 : (0 <= z)) (PreH19 : (z < n)) (PreH20 : (0 <= i)) (PreH21 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH22 : ((-1) <= last)) (PreH23 : (last < 26)) (PreH24 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH25 : (((@Zlength Z) (next_l)) = 26)) (PreH26 : (((@Zlength Z) (prev_l)) = 26)) (PreH27 : (((@Zlength Z) (used_l)) = 26)) (PreH28 : (((@Zlength Z) (seen_l)) = 26)) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH31 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH32 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH33 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
|--
  “ ((Znth last next_l 0) < 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "prev" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0))
  **  (IntArray.missing_i ( &( "prev" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_12 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0) ”
  &&  “ ((Znth last next_l 0) < 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "prev" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0))
  **  (IntArray.missing_i ( &( "prev" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_13 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0) ”
  &&  “ ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ ((Znth last next_l 0) >= 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "prev" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0))
  **  (IntArray.missing_i ( &( "prev" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_14 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0) ”
  &&  “ ((Znth last next_l 0) < 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "next" ) ) last 0 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_15 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0) ”
  &&  “ ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ ((Znth last next_l 0) >= 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "next" ) ) last 0 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_16 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0) ”
  &&  “ ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ ((Znth last next_l 0) >= 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "next" ) ) last 0 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_17 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0) ”
  &&  “ ((Znth last next_l 0) < 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "next" ) ) + (last * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "next" ) ) last 0 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_18 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) < 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0) ”
  &&  “ ((Znth last next_l 0) < 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "prev" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "prev" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_19 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last)) (PreH2 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0)) (PreH3 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH4 : ((Znth last next_l 0) >= 0)) (PreH5 : (last >= 0)) (PreH6 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH7 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH8 : (last <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (z <= INT_MAX)) (PreH11 : (n <= INT_MAX)) (PreH12 : (last >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (z >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (n = ((@Zlength (@list Z)) (g)))) (PreH17 : (1 <= n)) (PreH18 : (n <= 100000)) (PreH19 : (((@Zlength (@list Z)) (rows)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH21 : (0 <= z)) (PreH22 : (z < n)) (PreH23 : (0 <= i)) (PreH24 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH25 : ((-1) <= last)) (PreH26 : (last < 26)) (PreH27 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH28 : (((@Zlength Z) (next_l)) = 26)) (PreH29 : (((@Zlength Z) (prev_l)) = 26)) (PreH30 : (((@Zlength Z) (used_l)) = 26)) (PreH31 : (((@Zlength Z) (seen_l)) = 26)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH34 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH35 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH36 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) = last) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) >= 0) ”
  &&  “ ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ ((Znth last next_l 0) >= 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "prev" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "prev" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_20 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH3 : ((Znth last next_l 0) >= 0)) (PreH4 : (last >= 0)) (PreH5 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH6 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH7 : (last <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (z <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (last >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (z >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (n = ((@Zlength (@list Z)) (g)))) (PreH16 : (1 <= n)) (PreH17 : (n <= 100000)) (PreH18 : (((@Zlength (@list Z)) (rows)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH20 : (0 <= z)) (PreH21 : (z < n)) (PreH22 : (0 <= i)) (PreH23 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH24 : ((-1) <= last)) (PreH25 : (last < 26)) (PreH26 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH27 : (((@Zlength Z) (next_l)) = 26)) (PreH28 : (((@Zlength Z) (prev_l)) = 26)) (PreH29 : (((@Zlength Z) (used_l)) = 26)) (PreH30 : (((@Zlength Z) (seen_l)) = 26)) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH33 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH34 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH35 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0) ”
  &&  “ ((Znth last next_l 0) = ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ ((Znth last next_l 0) >= 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "prev" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "prev" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_21 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (seen_l: (@list Z)) (saved_s: Z) (z: Z) (i: Z) (last: Z)  (PreH1 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0)) (PreH2 : ((Znth last next_l 0) < 0)) (PreH3 : (last >= 0)) (PreH4 : (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ))) (PreH5 : (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26)) (PreH6 : (last <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (z <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (last >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (z >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (n = ((@Zlength (@list Z)) (g)))) (PreH15 : (1 <= n)) (PreH16 : (n <= 100000)) (PreH17 : (((@Zlength (@list Z)) (rows)) = n)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX)))) (PreH19 : (0 <= z)) (PreH20 : (z < n)) (PreH21 : (0 <= i)) (PreH22 : (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))))) (PreH23 : ((-1) <= last)) (PreH24 : (last < 26)) (PreH25 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122)))) (PreH26 : (((@Zlength Z) (next_l)) = 26)) (PreH27 : (((@Zlength Z) (prev_l)) = 26)) (PreH28 : (((@Zlength Z) (used_l)) = 26)) (PreH29 : (((@Zlength Z) (seen_l)) = 26)) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH31 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH32 : (WordScanState g z i next_l prev_l used_l seen_l last )) (PreH33 : ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0)) (PreH34 : ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0)),
  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
|--
  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) prev_l 0) < 0) ”
  &&  “ ((Znth last next_l 0) < 0) ”
  &&  “ (last >= 0) ”
  &&  “ (0 <= ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) ”
  &&  “ (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) < 26) ”
  &&  “ (last <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (z <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (last >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (z >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))) <= 100000)) /\ (((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) /\ (valid_string ((@Znth (@list Z)) (k) (g) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (g) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z)))))) ”
  &&  “ ((-1) <= last) ”
  &&  “ (last < 26) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (g) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (g) ((@nil Z)))) (0)) <= 122))) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (seen_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (WordScanState g z i next_l prev_l used_l seen_l last ) ”
  &&  “ ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) seen_l 0) = 0) ”
  &&  (((( &( "prev" ) ) + (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "prev" ) ) ((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 ) 0 26 prev_l )
  **  (IntArray.full ( &( "next" ) ) 26 ((@replace_Znth Z) (last) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (next_l)) )
  **  (IntArray.full ( &( "seen" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (seen_l)) )
  **  (IntArray.full ( &( "used" ) ) 26 ((@replace_Znth Z) (((Znth i (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) 0) - 97 )) (1) (used_l)) )
  **  (CharArray.full saved_s (((@Zlength Z) (((@Znth (@list Z)) (z) (g) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (z) (g) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n z saved_s rows )
  **  (((words + (z * sizeof(PTR)))) # Ptr  |-> saved_s)
  **  (CharArray.undef_full out 64 )
.

Definition solver_partial_solve_wit_22 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : (start < 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (start < 26) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (TraversalState next_l prev_l used_l start visited_l output_l ) ”
  &&  (((( &( "used" ) ) + (start * sizeof(INT)))) # Int  |-> (Znth start used_l 0))
  **  (IntArray.missing_i ( &( "used" ) ) start 0 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
.

Definition solver_partial_solve_wit_23 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (len: Z)  (PreH1 : ((Znth start used_l 0) <> 0)) (PreH2 : (start < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l start visited_l output_l )),
  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((Znth start used_l 0) <> 0) ”
  &&  “ (start < 26) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (TraversalState next_l prev_l used_l start visited_l output_l ) ”
  &&  (((( &( "prev" ) ) + (start * sizeof(INT)))) # Int  |-> (Znth start prev_l 0))
  **  (IntArray.missing_i ( &( "prev" ) ) start 0 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
.

Definition solver_partial_solve_wit_24 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : (c >= 0)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= start)) (PreH7 : (start < 26)) (PreH8 : ((-1) <= c)) (PreH9 : (c < 26)) (PreH10 : (0 <= len)) (PreH11 : (len <= 26)) (PreH12 : (((@Zlength Z) (output_l)) = len)) (PreH13 : (((@Zlength Z) (next_l)) = 26)) (PreH14 : (((@Zlength Z) (prev_l)) = 26)) (PreH15 : (((@Zlength Z) (used_l)) = 26)) (PreH16 : (((@Zlength Z) (visited_l)) = 26)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH19 : (GraphBuildState g n next_l prev_l used_l )) (PreH20 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (c >= 0) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < 26) ”
  &&  “ ((-1) <= c) ”
  &&  “ (c < 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (PathScanState next_l prev_l used_l start c visited_l output_l ) ”
  &&  (((( &( "visited" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c visited_l 0))
  **  (IntArray.missing_i ( &( "visited" ) ) c 0 26 visited_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
.

Definition solver_partial_solve_wit_25 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((Znth c visited_l 0) = 0) ”
  &&  “ (c >= 0) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < 26) ”
  &&  “ ((-1) <= c) ”
  &&  “ (c < 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (PathScanState next_l prev_l used_l start c visited_l output_l ) ”
  &&  (((( &( "visited" ) ) + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "visited" ) ) c 0 26 visited_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
.

Definition solver_partial_solve_wit_26 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((Znth c visited_l 0) = 0) ”
  &&  “ (c >= 0) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < 26) ”
  &&  “ ((-1) <= c) ”
  &&  “ (c < 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (PathScanState next_l prev_l used_l start c visited_l output_l ) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharArray.seg out 0 len output_l )
.

Definition solver_partial_solve_wit_27 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (start: Z) (c: Z) (len: Z)  (PreH1 : ((Znth c visited_l 0) = 0)) (PreH2 : (c >= 0)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= start)) (PreH8 : (start < 26)) (PreH9 : ((-1) <= c)) (PreH10 : (c < 26)) (PreH11 : (0 <= len)) (PreH12 : (len <= 26)) (PreH13 : (((@Zlength Z) (output_l)) = len)) (PreH14 : (((@Zlength Z) (next_l)) = 26)) (PreH15 : (((@Zlength Z) (prev_l)) = 26)) (PreH16 : (((@Zlength Z) (used_l)) = 26)) (PreH17 : (((@Zlength Z) (visited_l)) = 26)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH20 : (GraphBuildState g n next_l prev_l used_l )) (PreH21 : (PathScanState next_l prev_l used_l start c visited_l output_l )),
  (CharArray.seg out 0 (len + 1 ) ((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
|--
  “ ((Znth c visited_l 0) = 0) ”
  &&  “ (c >= 0) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= start) ”
  &&  “ (start < 26) ”
  &&  “ ((-1) <= c) ”
  &&  “ (c < 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (PathScanState next_l prev_l used_l start c visited_l output_l ) ”
  &&  (((( &( "next" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c next_l 0))
  **  (IntArray.missing_i ( &( "next" ) ) c 0 26 next_l )
  **  (CharArray.seg out 0 (len + 1 ) ((@app Z) (output_l) (((@cons Z) ((97 + c )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  (IntArray.full ( &( "visited" ) ) 26 ((@replace_Znth Z) (c) (1) (visited_l)) )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
.

Definition solver_partial_solve_wit_28 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : (c < 26)) (PreH2 : (n = ((@Zlength (@list Z)) (g)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c <= 26)) (PreH8 : (0 <= len)) (PreH9 : (len <= 26)) (PreH10 : (((@Zlength Z) (output_l)) = len)) (PreH11 : (((@Zlength Z) (next_l)) = 26)) (PreH12 : (((@Zlength Z) (prev_l)) = 26)) (PreH13 : (((@Zlength Z) (used_l)) = 26)) (PreH14 : (((@Zlength Z) (visited_l)) = 26)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH17 : (GraphBuildState g n next_l prev_l used_l )) (PreH18 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH19 : (CoverageScanState used_l visited_l c )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (c < 26) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (TraversalState next_l prev_l used_l 26 visited_l output_l ) ”
  &&  “ (CoverageScanState used_l visited_l c ) ”
  &&  (((( &( "used" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c used_l 0))
  **  (IntArray.missing_i ( &( "used" ) ) c 0 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
.

Definition solver_partial_solve_wit_29 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (c: Z) (len: Z)  (PreH1 : ((Znth c used_l 0) <> 0)) (PreH2 : (c < 26)) (PreH3 : (n = ((@Zlength (@list Z)) (g)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 26)) (PreH9 : (0 <= len)) (PreH10 : (len <= 26)) (PreH11 : (((@Zlength Z) (output_l)) = len)) (PreH12 : (((@Zlength Z) (next_l)) = 26)) (PreH13 : (((@Zlength Z) (prev_l)) = 26)) (PreH14 : (((@Zlength Z) (used_l)) = 26)) (PreH15 : (((@Zlength Z) (visited_l)) = 26)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26)))) (PreH18 : (GraphBuildState g n next_l prev_l used_l )) (PreH19 : (TraversalState next_l prev_l used_l 26 visited_l output_l )) (PreH20 : (CoverageScanState used_l visited_l c )),
  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ ((Znth c used_l 0) <> 0) ”
  &&  “ (c < 26) ”
  &&  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 26) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (((@Zlength Z) (next_l)) = 26) ”
  &&  “ (((@Zlength Z) (prev_l)) = 26) ”
  &&  “ (((@Zlength Z) (used_l)) = 26) ”
  &&  “ (((@Zlength Z) (visited_l)) = 26) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (next_l) ((-1)))) /\ (((@Znth Z) (k) (next_l) ((-1))) < 26))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 26)) -> (((-1) <= ((@Znth Z) (k) (prev_l) ((-1)))) /\ (((@Znth Z) (k) (prev_l) ((-1))) < 26))) ”
  &&  “ (GraphBuildState g n next_l prev_l used_l ) ”
  &&  “ (TraversalState next_l prev_l used_l 26 visited_l output_l ) ”
  &&  “ (CoverageScanState used_l visited_l c ) ”
  &&  (((( &( "visited" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c visited_l 0))
  **  (IntArray.missing_i ( &( "visited" ) ) c 0 26 visited_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
.

Definition solver_partial_solve_wit_30 :=
forall (g: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (words: Z) (out: Z) (next_l: (@list Z)) (prev_l: (@list Z)) (used_l: (@list Z)) (visited_l: (@list Z)) (output_l: (@list Z)) (len: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (g)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength (@list Z)) (rows)) = n)) (PreH5 : (0 <= len)) (PreH6 : (len <= 26)) (PreH7 : (((@Zlength Z) (output_l)) = len)) (PreH8 : (SuccessfulTraversal g next_l prev_l used_l visited_l output_l )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
  **  (CharArray.undef_seg out len 64 )
|--
  “ (n = ((@Zlength (@list Z)) (g))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= len) ”
  &&  “ (len <= 26) ”
  &&  “ (((@Zlength Z) (output_l)) = len) ”
  &&  “ (SuccessfulTraversal g next_l prev_l used_l visited_l output_l ) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg out (len + 1 ) 64 )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.full ( &( "next" ) ) 26 next_l )
  **  (IntArray.full ( &( "prev" ) ) 26 prev_l )
  **  (IntArray.full ( &( "used" ) ) 26 used_l )
  **  (IntArray.full ( &( "visited" ) ) 26 visited_l )
  **  (CharArray.seg out 0 len output_l )
.

Module Type VC_Correct.

Include string_Strategy_Correct.
Include ptr_array2_Strategy_Correct.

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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3.
Axiom proof_of_solver_entail_wit_7_4 : solver_entail_wit_7_4.
Axiom proof_of_solver_entail_wit_7_5 : solver_entail_wit_7_5.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1.
Axiom proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Axiom proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Axiom proof_of_solver_entail_wit_16 : solver_entail_wit_16.
Axiom proof_of_solver_entail_wit_17_1 : solver_entail_wit_17_1.
Axiom proof_of_solver_entail_wit_17_2 : solver_entail_wit_17_2.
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

End VC_Correct.
