From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P042_1551C_interesting_story_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ *  * i8; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (words_data: (@list (@list Z))),
ALL (rows: (@list (@list Z))),
HoareFun ([ *  * i8; i32], i32)%ctype
  (fun '((_ as words), (_ as n)) =>
  (“ (1 <= ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (((@Zlength (@list Z)) (words_data)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant))))) ”
  &&  “ forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  (CharPtrArray2.full words n rows )))
  (fun '((_ as words), (_ as n)) retval =>
  (“ (Spec words_data retval ) ”
  &&  (CharPtrArray2.full words n rows )))
  F.
End solver.
Module free.
Definition free_int : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (IntArray.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module qsort.
Definition default : naive_C_Rules.Spec ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT)) ”
  &&  (IntArray.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (decreasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (IntArray.full base nmemb sorted )))
  F.
End qsort.
Module malloc.
Definition malloc_int : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (IntArray.undef_full retval cap )))
  F.
End malloc.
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
Module free.
Definition free_int : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int.
End free.
Module qsort.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End qsort.
Module malloc.
Definition malloc_int : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int.
End malloc.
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

(*----- Function cmp_desc -----*)

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength (@list Z)) (words_data)))) (PreH2 : (((@Zlength (@list Z)) (words_data)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant)))))) (PreH4 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX)))),
  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full words n rows )
|--
  “ ((5 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (5 * n )) ”
.

Definition solver_safety_wit_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength (@list Z)) (words_data)))) (PreH2 : (((@Zlength (@list Z)) (words_data)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant)))))) (PreH4 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX)))),
  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full words n rows )
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition solver_safety_wit_3 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength (@list Z)) (words_data)))) (PreH3 : (((@Zlength (@list Z)) (words_data)) <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant)))))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH8 : (((@Zlength (@list Z)) (rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval (5 * n ) )
  **  ((( &( "score" ) )) # Ptr  |-> retval)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full words n rows )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (row_ptr: Z) (i: Z) (score: Z) (retval: Z)  (PreH1 : (retval = (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full ( &( "cnt" ) ) 5 ((@repeat_Z Z) (0) (5)) )
  **  (store_string row_ptr ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 )) ”
.

Definition solver_safety_wit_6 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_7 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) ”
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) ”
).

Definition solver_safety_wit_7_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_7_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((INT_MIN) <= ((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 ((@replace_Znth Z) (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) (cnt_data)) )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 ((@replace_Znth Z) (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) (cnt_data)) )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH16 : (((@Zlength Z) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem )) (PreH18 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH11 : (0 <= c)) (PreH12 : (c <= 5)) (PreH13 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH14 : (((@Zlength Z) (cnt_data)) = 5)) (PreH15 : (ScoreRowState words_data i c score_mem )) (PreH16 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition solver_safety_wit_13 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (((c * n ) + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c * n ) + i )) ”
.

Definition solver_safety_wit_14 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ ((c * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c * n )) ”
.

Definition solver_safety_wit_15 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (((2 * (Znth c cnt_data 0) ) - len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * (Znth c cnt_data 0) ) - len )) ”
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (((2 * (Znth c cnt_data 0) ) - len ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * (Znth c cnt_data 0) ) - len )) ”
).

Definition solver_safety_wit_15_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (((2 * (Znth c cnt_data 0) ) - len ) <= INT_MAX) ”
.

Definition solver_safety_wit_15_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((INT_MIN) <= ((2 * (Znth c cnt_data 0) ) - len )) ”
.

Definition solver_safety_wit_16 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((2 * (Znth c cnt_data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * (Znth c cnt_data 0) )) ”
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((2 * (Znth c cnt_data 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * (Znth c cnt_data 0) )) ”
).

Definition solver_safety_wit_16_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((2 * (Znth c cnt_data 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_16_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((INT_MIN) <= (2 * (Znth c cnt_data 0) )) ”
.

Definition solver_safety_wit_17 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_18 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.mixed_full score (5 * n ) ((@replace_Znth (@option Z)) (((c * n ) + i )) (((@Some Z) (((2 * (Znth c cnt_data 0) ) - len )))) (score_mem)) )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.mixed_full score (5 * n ) ((@replace_Znth (@option Z)) (((c * n ) + i )) (((@Some Z) (((2 * (Znth c cnt_data 0) ) - len )))) (score_mem)) )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : (0 <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (((@Zlength Z) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem )) (PreH17 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : (0 <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (((@Zlength Z) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem )) (PreH17 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH7 : (ScoreTable words_data scores )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH7 : (ScoreTable words_data scores )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_24 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c <= 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH11 : (PreparedScoreTable words_data c scores )) (PreH12 : (AnswerState words_data c answer )) (PreH13 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition solver_safety_wit_25 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (before: (@list Z)) (block: (@list Z)) (after: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (PreparedScoreTable words_data c ((@app Z) (before) (((@app Z) (block) (after)))) )) (PreH11 : (AnswerState words_data c answer )) (PreH12 : (((@Zlength Z) (before)) = (c * n ))) (PreH13 : (((@Zlength Z) (block)) = n)) (PreH14 : (((@Zlength Z) (after)) = (((5 - c ) - 1 ) * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (block)))) -> (((-200000) <= ((@Znth Z) (p) (block) (0))) /\ (((@Znth Z) (p) (block) (0)) <= 200000)))),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.seg score 0 (c * n ) before )
  **  (IntArray.full (score + ((c * n ) * sizeof(INT))) n block )
  **  (IntArray.seg score ((c + 1 ) * n ) (5 * n ) after )
|--
  “ ((c * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c * n )) ”
.

Definition solver_safety_wit_26 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH11 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH12 : (AnswerState words_data c answer )) (PreH13 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  ((( &( "take" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_27 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH11 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH12 : (AnswerState words_data c answer )) (PreH13 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_28 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (Znth ((c * n ) + take ) scores 0) )) ”
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (Znth ((c * n ) + take ) scores 0) )) ”
).

Definition solver_safety_wit_28_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_28_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((INT_MIN) <= (sum + (Znth ((c * n ) + take ) scores 0) )) ”
.

Definition solver_safety_wit_29 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (((c * n ) + take ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c * n ) + take )) ”
.

Definition solver_safety_wit_30 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ ((c * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c * n )) ”
.

Definition solver_safety_wit_31 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_32 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (Znth ((c * n ) + take ) scores 0) )) ”
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (sum + (Znth ((c * n ) + take ) scores 0) )) ”
).

Definition solver_safety_wit_32_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_32_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((INT_MIN) <= (sum + (Znth ((c * n ) + take ) scores 0) )) ”
.

Definition solver_safety_wit_33 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ (((c * n ) + take ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c * n ) + take )) ”
.

Definition solver_safety_wit_34 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((c * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c * n )) ”
.

Definition solver_safety_wit_35 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth ((c * n ) + take ) scores 0) ))
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ ((take + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (take + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "take" ) )) # Int  |-> take)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (Znth ((c * n ) + take ) scores 0) ))
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> take)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_38 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> take)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_39 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_40 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (CharPtrArray2.full words n rows )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength (@list Z)) (words_data)))) (PreH3 : (((@Zlength (@list Z)) (words_data)) <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant)))))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH8 : (((@Zlength (@list Z)) (rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX)))),
  (IntArray.undef_full retval (5 * n ) )
  **  (CharPtrArray2.full words n rows )
|--
  EX (score_mem: (@list (@option Z))) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (ScoreBuildState words_data 0 score_mem ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.mixed_full retval (5 * n ) score_mem )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (retval <> 0)) (PreH2 : (1 <= ((@Zlength (@list Z)) (words_data)))) (PreH3 : (((@Zlength (@list Z)) (words_data)) <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant)))))) (PreH5 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH8 : (((@Zlength (@list Z)) (rows)) = n)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX)))),
  (IntArray.undef_full retval (5 * n ) )
|--
  EX (score_mem: (@list (@option Z))) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (ScoreBuildState words_data 0 score_mem ) ”
  &&  (IntArray.mixed_full retval (5 * n ) score_mem )
).

Definition solver_entail_wit_2 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (score: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  EX (score_mem_2: (@list (@option Z)))  (row_ptr: Z) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength (@option Z)) (score_mem_2)) = (5 * n )) ”
  &&  “ (ScoreBuildState words_data i score_mem_2 ) ”
  &&  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (CharArray.full row_ptr ((@Zlength Z) ((Znth i rows inhabitant))) (Znth i rows inhabitant) )
|--
  (CharArray.full row_ptr ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
).

Definition solver_entail_wit_2_split_goal_spatial :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (CharArray.full row_ptr ((@Zlength Z) ((Znth i rows inhabitant))) (Znth i rows inhabitant) )
|--
  (CharArray.full row_ptr ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
.

Definition solver_entail_wit_3 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (row_ptr: Z) (i: Z) (score: Z) (retval: Z)  (PreH1 : (retval = (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (IntArray.full ( &( "cnt" ) ) 5 ((@repeat_Z Z) (0) (5)) )
  **  (store_string row_ptr ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  EX (score_mem_2: (@list (@option Z)))  (cnt_data: (@list Z))  (row_ptr_2: Z) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (retval = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < retval)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (((@Zlength (@option Z)) (score_mem_2)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data)) = 5) ”
  &&  “ (ScoreBuildState words_data i score_mem_2 ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) 0 cnt_data ) ”
  &&  (CharPtrArray2.missing_i words n i row_ptr_2 rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (retval + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem_2 )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (retval: Z)  (PreH1 : (retval = (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) 0 ((@repeat_Z Z) (0) (5)) ) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (5)))) = 5) ”
  &&  “ (0 <= retval) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101))) ”
  &&  “ (retval = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (retval: Z)  (PreH1 : (retval = (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) 0 ((@repeat_Z Z) (0) (5)) )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (retval: Z)  (PreH1 : (retval = (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (((@Zlength Z) (((@repeat_Z Z) (0) (5)))) = 5)
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (retval: Z)  (PreH1 : (retval = (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (0 <= retval)
.

Definition solver_entail_wit_3_split_goal_4 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (retval: Z)  (PreH1 : (retval = (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  forall (q : Z), (((0 <= q) /\ (q < (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))
.

Definition solver_entail_wit_3_split_goal_5 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (retval: Z)  (PreH1 : (retval = (string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (retval = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))
.

Definition solver_entail_wit_4 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (j < len)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH16 : (((@Zlength Z) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem )) (PreH18 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 )) ”
  &&  “ ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j < len) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= len) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data)) = 5) ”
  &&  “ (ScoreBuildState words_data i score_mem ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j < len)) (PreH10 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH21 : (0 <= j)) (PreH22 : (j <= len)) (PreH23 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH24 : (((@Zlength Z) (cnt_data)) = 5)) (PreH25 : (ScoreBuildState words_data i score_mem )) (PreH26 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  TT && emp 
|--
  “ ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5) ”
  &&  “ (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 )) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j < len)) (PreH10 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH21 : (0 <= j)) (PreH22 : (j <= len)) (PreH23 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH24 : (((@Zlength Z) (cnt_data)) = 5)) (PreH25 : (ScoreBuildState words_data i score_mem )) (PreH26 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (j <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j < len)) (PreH10 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH21 : (0 <= j)) (PreH22 : (j <= len)) (PreH23 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH24 : (((@Zlength Z) (cnt_data)) = 5)) (PreH25 : (ScoreBuildState words_data i score_mem )) (PreH26 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))
.

Definition solver_entail_wit_5 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 ((@replace_Znth Z) (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) (cnt_data)) )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  EX (score_mem_2: (@list (@option Z)))  (cnt_data_2: (@list Z))  (row_ptr_2: Z) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= len) ”
  &&  “ (((@Zlength (@option Z)) (score_mem_2)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data_2)) = 5) ”
  &&  “ (ScoreBuildState words_data i score_mem_2 ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) (j + 1 ) cnt_data_2 ) ”
  &&  (CharPtrArray2.missing_i words n i row_ptr_2 rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem_2 )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) (j + 1 ) ((@replace_Znth Z) (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) (cnt_data)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) (cnt_data)))) = 5) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) (j + 1 ) ((@replace_Znth Z) (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) (cnt_data)) )
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (((@Zlength Z) (((@replace_Znth Z) (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0) + 1 )) (cnt_data)))) = 5)
.

Definition solver_entail_wit_6 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH16 : (((@Zlength Z) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem )) (PreH18 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  EX (score_mem_2: (@list (@option Z)))  (cnt_data_2: (@list Z))  (row_ptr_2: Z) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 5) ”
  &&  “ (((@Zlength (@option Z)) (score_mem_2)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data_2)) = 5) ”
  &&  “ (ScoreRowState words_data i 0 score_mem_2 ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data_2 ) ”
  &&  (CharPtrArray2.missing_i words n i row_ptr_2 rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem_2 )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH16 : (((@Zlength Z) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem )) (PreH18 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  TT && emp 
|--
  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data ) ”
  &&  “ (ScoreRowState words_data i 0 score_mem ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH16 : (((@Zlength Z) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem )) (PreH18 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (j: Z)  (PreH1 : (j >= len)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH13 : (0 <= j)) (PreH14 : (j <= len)) (PreH15 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH16 : (((@Zlength Z) (cnt_data)) = 5)) (PreH17 : (ScoreBuildState words_data i score_mem )) (PreH18 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (ScoreRowState words_data i 0 score_mem )
.

Definition solver_entail_wit_7 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : (0 <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (((@Zlength Z) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem )) (PreH17 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (0 <= ((c * n ) + i )) ”
  &&  “ (((c * n ) + i ) < (5 * n )) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (c < 5) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 5) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data)) = 5) ”
  &&  “ (ScoreRowState words_data i c score_mem ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data ) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (c: Z)  (PreH1 : (c <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (c >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (c < 5)) (PreH10 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH20 : (0 <= c)) (PreH21 : (c <= 5)) (PreH22 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH23 : (((@Zlength Z) (cnt_data)) = 5)) (PreH24 : (ScoreRowState words_data i c score_mem )) (PreH25 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  TT && emp 
|--
  “ (((c * n ) + i ) < (5 * n )) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (c: Z)  (PreH1 : (c <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (c >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (c < 5)) (PreH10 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH11 : (1 <= n)) (PreH12 : (n <= 200000)) (PreH13 : ((TotalLength (words_data)) <= 200000)) (PreH14 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH15 : (((@Zlength (@list Z)) (rows)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH20 : (0 <= c)) (PreH21 : (c <= 5)) (PreH22 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH23 : (((@Zlength Z) (cnt_data)) = 5)) (PreH24 : (ScoreRowState words_data i c score_mem )) (PreH25 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (((c * n ) + i ) < (5 * n ))
.

Definition solver_entail_wit_8 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.mixed_full score (5 * n ) ((@replace_Znth (@option Z)) (((c * n ) + i )) (((@Some Z) (((2 * (Znth c cnt_data 0) ) - len )))) (score_mem)) )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
|--
  EX (score_mem_2: (@list (@option Z)))  (cnt_data_2: (@list Z))  (row_ptr_2: Z) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= 5) ”
  &&  “ (((@Zlength (@option Z)) (score_mem_2)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data_2)) = 5) ”
  &&  “ (ScoreRowState words_data i (c + 1 ) score_mem_2 ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data_2 ) ”
  &&  (CharPtrArray2.missing_i words n i row_ptr_2 rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem_2 )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (c: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  TT && emp 
|--
  “ (ScoreRowState words_data i (c + 1 ) ((@replace_Znth (@option Z)) (((c * n ) + i )) (((@Some Z) (((2 * (Znth c cnt_data 0) ) - len )))) (score_mem)) ) ”
  &&  “ (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (((c * n ) + i )) (((@Some Z) (((2 * (Znth c cnt_data 0) ) - len )))) (score_mem)))) = (5 * n )) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (c: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (ScoreRowState words_data i (c + 1 ) ((@replace_Znth (@option Z)) (((c * n ) + i )) (((@Some Z) (((2 * (Znth c cnt_data 0) ) - len )))) (score_mem)) )
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (i: Z) (len: Z) (c: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (((@Zlength (@option Z)) (((@replace_Znth (@option Z)) (((c * n ) + i )) (((@Some Z) (((2 * (Znth c cnt_data 0) ) - len )))) (score_mem)))) = (5 * n ))
.

Definition solver_entail_wit_9 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : (0 <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (((@Zlength Z) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem )) (PreH17 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  EX (score_mem_2: (@list (@option Z))) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength (@option Z)) (score_mem_2)) = (5 * n )) ”
  &&  “ (ScoreBuildState words_data (i + 1 ) score_mem_2 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.mixed_full score (5 * n ) score_mem_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : (0 <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (((@Zlength Z) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem )) (PreH17 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
|--
  “ (ScoreBuildState words_data (i + 1 ) score_mem ) ”
  &&  (CharPtrArray2.full words n rows )
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : (0 <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (((@Zlength Z) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem )) (PreH17 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
|--
  “ (ScoreBuildState words_data (i + 1 ) score_mem ) ”
.

Definition solver_entail_wit_9_split_goal_spatial :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH12 : (0 <= c)) (PreH13 : (c <= 5)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (((@Zlength Z) (cnt_data)) = 5)) (PreH16 : (ScoreRowState words_data i c score_mem )) (PreH17 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
|--
  (CharPtrArray2.full words n rows )
.

Definition solver_entail_wit_10 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (score: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  EX (scores: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (((@Zlength Z) (scores)) = (5 * n )) ”
  &&  “ (ScoreTable words_data scores ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (score_mem: (@list (@option Z))) (i: Z) (score: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH12 : (ScoreBuildState words_data i score_mem )),
  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  EX (scores: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (((@Zlength Z) (scores)) = (5 * n )) ”
  &&  “ (ScoreTable words_data scores ) ”
  &&  (IntArray.full score (5 * n ) scores )
).

Definition solver_entail_wit_11 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH7 : (ScoreTable words_data scores )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
|--
  EX (scores_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 5) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (scores_2)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data 0 scores_2 ) ”
  &&  “ (AnswerState words_data 0 0 ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores_2) (0))) /\ (((@Znth Z) (p) (scores_2) (0)) <= 200000))) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z))  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH7 : (ScoreTable words_data scores )),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000))) ”
  &&  “ (AnswerState words_data 0 0 ) ”
  &&  “ (PreparedScoreTable words_data 0 scores ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z))  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH7 : (ScoreTable words_data scores )),
  forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))
.

Definition solver_entail_wit_11_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z))  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH7 : (ScoreTable words_data scores )),
  (AnswerState words_data 0 0 )
.

Definition solver_entail_wit_11_split_goal_3 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z))  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH7 : (ScoreTable words_data scores )),
  (PreparedScoreTable words_data 0 scores )
.

Definition solver_entail_wit_12 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data c scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
|--
  EX (before: (@list Z))  (block: (@list Z))  (after: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (PreparedScoreTable words_data c ((@app Z) (before) (((@app Z) (block) (after)))) ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (((@Zlength Z) (before)) = (c * n )) ”
  &&  “ (((@Zlength Z) (block)) = n) ”
  &&  “ (((@Zlength Z) (after)) = (((5 - c ) - 1 ) * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (block)))) -> (((-200000) <= ((@Znth Z) (p) (block) (0))) /\ (((@Znth Z) (p) (block) (0)) <= 200000))) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.seg score 0 (c * n ) before )
  **  (IntArray.full (score + ((c * n ) * sizeof(INT))) n block )
  **  (IntArray.seg score ((c + 1 ) * n ) (5 * n ) after )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (c < 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data c scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  (IntArray.full score (5 * n ) scores )
|--
  EX (before: (@list Z))  (block: (@list Z))  (after: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (PreparedScoreTable words_data c ((@app Z) (before) (((@app Z) (block) (after)))) ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (((@Zlength Z) (before)) = (c * n )) ”
  &&  “ (((@Zlength Z) (block)) = n) ”
  &&  “ (((@Zlength Z) (after)) = (((5 - c ) - 1 ) * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (block)))) -> (((-200000) <= ((@Znth Z) (p) (block) (0))) /\ (((@Znth Z) (p) (block) (0)) <= 200000))) ”
  &&  (IntArray.seg score 0 (c * n ) before )
  **  (IntArray.full (score + ((c * n ) * sizeof(INT))) n block )
  **  (IntArray.seg score ((c + 1 ) * n ) (5 * n ) after )
).

Definition solver_entail_wit_13 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (before: (@list Z)) (block: (@list Z)) (after: (@list Z)) (c: Z) (answer: Z) (score: Z) (sorted: (@list Z))  (PreH1 : (Permutation block sorted )) (PreH2 : (decreasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((TotalLength (words_data)) <= 200000)) (PreH8 : (((@Zlength (@list Z)) (rows)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c < 5)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= n)) (PreH13 : (PreparedScoreTable words_data c ((@app Z) (before) (((@app Z) (block) (after)))) )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (((@Zlength Z) (before)) = (c * n ))) (PreH16 : (((@Zlength Z) (block)) = n)) (PreH17 : (((@Zlength Z) (after)) = (((5 - c ) - 1 ) * n ))) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (block)))) -> (((-200000) <= ((@Znth Z) (p) (block) (0))) /\ (((@Znth Z) (p) (block) (0)) <= 200000)))),
  (IntArray.full (score + ((c * n ) * sizeof(INT))) n sorted )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.seg score 0 (c * n ) before )
  **  (IntArray.seg score ((c + 1 ) * n ) (5 * n ) after )
|--
  EX (scores: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (((@Zlength Z) (scores)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000))) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (before: (@list Z)) (block: (@list Z)) (after: (@list Z)) (c: Z) (answer: Z) (score: Z) (sorted: (@list Z))  (PreH1 : (Permutation block sorted )) (PreH2 : (decreasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : ((TotalLength (words_data)) <= 200000)) (PreH8 : (((@Zlength (@list Z)) (rows)) = n)) (PreH9 : (0 <= c)) (PreH10 : (c < 5)) (PreH11 : (0 <= answer)) (PreH12 : (answer <= n)) (PreH13 : (PreparedScoreTable words_data c ((@app Z) (before) (((@app Z) (block) (after)))) )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (((@Zlength Z) (before)) = (c * n ))) (PreH16 : (((@Zlength Z) (block)) = n)) (PreH17 : (((@Zlength Z) (after)) = (((5 - c ) - 1 ) * n ))) (PreH18 : forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (block)))) -> (((-200000) <= ((@Znth Z) (p) (block) (0))) /\ (((@Znth Z) (p) (block) (0)) <= 200000)))),
  (IntArray.full (score + ((c * n ) * sizeof(INT))) n sorted )
  **  (IntArray.seg score 0 (c * n ) before )
  **  (IntArray.seg score ((c + 1 ) * n ) (5 * n ) after )
|--
  EX (scores: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (((@Zlength Z) (scores)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000))) ”
  &&  (IntArray.full score (5 * n ) scores )
).

Definition solver_entail_wit_14 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH11 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH12 : (AnswerState words_data c answer )) (PreH13 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
|--
  EX (scores_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (((@Zlength Z) (scores_2)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores_2 ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores_2) (0))) /\ (((@Znth Z) (p) (scores_2) (0)) <= 200000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= ((c * n ) + 0 )) ”
  &&  “ ((0 < n) -> (((c * n ) + 0 ) < (5 * n ))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 200000) ”
  &&  “ (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores_2)) 0 0 ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH11 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH12 : (AnswerState words_data c answer )) (PreH13 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  TT && emp 
|--
  “ (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) 0 0 ) ”
  &&  “ ((0 < n) -> (((c * n ) + 0 ) < (5 * n ))) ”
  &&  emp
).

Definition solver_entail_wit_14_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH11 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH12 : (AnswerState words_data c answer )) (PreH13 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) 0 0 )
.

Definition solver_entail_wit_14_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH11 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH12 : (AnswerState words_data c answer )) (PreH13 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  ((0 < n) -> (((c * n ) + 0 ) < (5 * n )))
.

Definition solver_entail_wit_15 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  (CharPtrArray2.full words n rows )
|--
  EX (scores_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (((@Zlength Z) (scores_2)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores_2 ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores_2)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores_2) (0))) /\ (((@Znth Z) (p) (scores_2) (0)) <= 200000))) ”
  &&  “ (0 <= (take + 1 )) ”
  &&  “ ((take + 1 ) <= n) ”
  &&  “ (0 <= ((c * n ) + (take + 1 ) )) ”
  &&  “ (((take + 1 ) < n) -> (((c * n ) + (take + 1 ) ) < (5 * n ))) ”
  &&  “ (0 <= (sum + (Znth ((c * n ) + take ) scores 0) )) ”
  &&  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) <= 200000) ”
  &&  “ (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores_2)) (take + 1 ) (sum + (Znth ((c * n ) + take ) scores 0) ) ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  TT && emp 
|--
  “ (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) (take + 1 ) (sum + (Znth ((c * n ) + take ) scores 0) ) ) ”
  &&  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) <= 200000) ”
  &&  “ (((take + 1 ) < n) -> (((c * n ) + (take + 1 ) ) < (5 * n ))) ”
  &&  emp
).

Definition solver_entail_wit_15_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) (take + 1 ) (sum + (Znth ((c * n ) + take ) scores 0) ) )
.

Definition solver_entail_wit_15_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  ((sum + (Znth ((c * n ) + take ) scores 0) ) <= 200000)
.

Definition solver_entail_wit_15_split_goal_3 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (((take + 1 ) < n) -> (((c * n ) + (take + 1 ) ) < (5 * n )))
.

Definition solver_entail_wit_16_1 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
|--
  EX (scores_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (0 <= take) ”
  &&  “ (take <= n) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= 200000) ”
  &&  “ (((@Zlength Z) (scores_2)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores_2 ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores_2)) take sum ) ”
  &&  “ (LetterBest words_data (97 + c ) take ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : (take >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  TT && emp 
|--
  “ (LetterBest words_data (97 + c ) take ) ”
  &&  emp
).

Definition solver_entail_wit_16_1_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : (take >= n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (LetterBest words_data (97 + c ) take )
.

Definition solver_entail_wit_16_2 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) <= 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  (CharPtrArray2.full words n rows )
|--
  EX (scores_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (0 <= take) ”
  &&  “ (take <= n) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= 200000) ”
  &&  “ (((@Zlength Z) (scores_2)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores_2 ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores_2)) take sum ) ”
  &&  “ (LetterBest words_data (97 + c ) take ) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) <= 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  TT && emp 
|--
  “ (LetterBest words_data (97 + c ) take ) ”
  &&  emp
).

Definition solver_entail_wit_16_2_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) <= 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (LetterBest words_data (97 + c ) take )
.

Definition solver_entail_wit_17_1 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
|--
  EX (scores_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= 5) ”
  &&  “ (0 <= take) ”
  &&  “ (take <= n) ”
  &&  “ (((@Zlength Z) (scores_2)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores_2 ) ”
  &&  “ (AnswerState words_data (c + 1 ) take ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores_2) (0))) /\ (((@Znth Z) (p) (scores_2) (0)) <= 200000))) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000))) ”
  &&  “ (AnswerState words_data (c + 1 ) take ) ”
  &&  emp
).

Definition solver_entail_wit_17_1_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))
.

Definition solver_entail_wit_17_1_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : (take > answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  (AnswerState words_data (c + 1 ) take )
.

Definition solver_entail_wit_17_2 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
|--
  EX (scores_2: (@list Z)) ,
  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (((@Zlength Z) (scores_2)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores_2 ) ”
  &&  “ (AnswerState words_data (c + 1 ) answer ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores_2) (0))) /\ (((@Znth Z) (p) (scores_2) (0)) <= 200000))) ”
  &&  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores_2 )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  TT && emp 
|--
  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000))) ”
  &&  “ (AnswerState words_data (c + 1 ) answer ) ”
  &&  emp
).

Definition solver_entail_wit_17_2_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))
.

Definition solver_entail_wit_17_2_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z)  (PreH1 : (take <= answer)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (0 <= take)) (PreH12 : (take <= n)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= 200000)) (PreH15 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH16 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH17 : (AnswerState words_data c answer )) (PreH18 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )) (PreH19 : (LetterBest words_data (97 + c ) take )),
  (AnswerState words_data (c + 1 ) answer )
.

Definition solver_return_wit_1 :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data c scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  (CharPtrArray2.full words n rows )
|--
  “ (Spec words_data answer ) ”
  &&  (CharPtrArray2.full words n rows )
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data c scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  TT && emp 
|--
  “ (Spec words_data answer ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data c scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  (Spec words_data answer )
.

Definition solver_partial_solve_wit_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength (@list Z)) (words_data)))) (PreH2 : (((@Zlength (@list Z)) (words_data)) <= 200000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant)))))) (PreH4 : forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX)))),
  (CharPtrArray2.full words n rows )
|--
  “ (0 <= (5 * n )) ”
  &&  “ (((5 * n ) * sizeof(INT) ) = ((5 * n ) * sizeof(INT) )) ”
  &&  “ (1 <= ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (((@Zlength (@list Z)) (words_data)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) -> (0 < ((@Zlength Z) ((Znth i words_data inhabitant))))) ”
  &&  “ forall (i : Z), forall (j : Z), (((((0 <= i) /\ (i < ((@Zlength (@list Z)) (words_data)))) /\ (0 <= j)) /\ (j < ((@Zlength Z) ((Znth i words_data inhabitant))))) -> ((97 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((((@Znth (@list Z)) (i) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  (CharPtrArray2.full words n rows )
.

Definition solver_partial_solve_wit_2_pure :=
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (row_ptr: Z) (i: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH11 : (ScoreBuildState words_data i score_mem )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX) ”
  &&  “ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) ) ”
) \/
(
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (row_ptr: Z) (i: Z) (score: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((TotalLength (words_data)) <= 200000)) (PreH9 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH10 : (((@Zlength (@list Z)) (rows)) = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (ScoreBuildState words_data i score_mem )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) ) ”
  &&  “ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX) ”
).

Definition solver_partial_solve_wit_2_pure_split_goal_1 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (row_ptr: Z) (i: Z) (score: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((TotalLength (words_data)) <= 200000)) (PreH9 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH10 : (((@Zlength (@list Z)) (rows)) = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (ScoreBuildState words_data i score_mem )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) ) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_2 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (row_ptr: Z) (i: Z) (score: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (i >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : ((TotalLength (words_data)) <= 200000)) (PreH9 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH10 : (((@Zlength (@list Z)) (rows)) = n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH15 : (ScoreBuildState words_data i score_mem )),
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "words" ) )) # Ptr  |-> words)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  ((( &( "score" ) )) # Ptr  |-> score)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX) ”
.

Definition solver_partial_solve_wit_2_aux :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (row_ptr: Z) (i: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH11 : (ScoreBuildState words_data i score_mem )),
  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (valid_string ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) ) ”
  &&  “ ((string_length (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) < INT_MAX) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (ScoreBuildState words_data i score_mem ) ”
  &&  (store_string row_ptr ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
.

Definition solver_partial_solve_wit_2 := solver_partial_solve_wit_2_pure -> solver_partial_solve_wit_2_aux.

Definition solver_partial_solve_wit_3 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 )) ”
  &&  “ ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j < len) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= len) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data)) = 5) ”
  &&  “ (ScoreBuildState words_data i score_mem ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data ) ”
  &&  (((row_ptr + (j * sizeof(CHAR)))) # Char  |-> (Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0))
  **  (CharArray.missing_i row_ptr j 0 (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
.

Definition solver_partial_solve_wit_4 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 )) ”
  &&  “ ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j < len) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= len) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data)) = 5) ”
  &&  “ (ScoreBuildState words_data i score_mem ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data ) ”
  &&  (((( &( "cnt" ) ) + (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) cnt_data 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) 0 5 cnt_data )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
.

Definition solver_partial_solve_wit_5 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (j: Z) (score: Z)  (PreH1 : (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ))) (PreH2 : ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5)) (PreH3 : (len <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (j < len)) (PreH8 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : ((TotalLength (words_data)) <= 200000)) (PreH12 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH13 : (((@Zlength (@list Z)) (rows)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101)))) (PreH19 : (0 <= j)) (PreH20 : (j <= len)) (PreH21 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH22 : (((@Zlength Z) (cnt_data)) = 5)) (PreH23 : (ScoreBuildState words_data i score_mem )) (PreH24 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (0 <= (((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 )) ”
  &&  “ ((((@Znth Z) (j) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) - 97 ) < 5) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (j < len) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < len)) -> ((97 <= ((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0))) /\ (((@Znth Z) (q) ((c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) (0)) <= 101))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= len) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data)) = 5) ”
  &&  “ (ScoreBuildState words_data i score_mem ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) j cnt_data ) ”
  &&  (((( &( "cnt" ) ) + (((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth j (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) 0) - 97 ) 0 5 cnt_data )
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (IntArray.mixed_full score (5 * n ) score_mem )
.

Definition solver_partial_solve_wit_6 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
|--
  “ (0 <= ((c * n ) + i )) ”
  &&  “ (((c * n ) + i ) < (5 * n )) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (c < 5) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 5) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data)) = 5) ”
  &&  “ (ScoreRowState words_data i c score_mem ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data ) ”
  &&  (((( &( "cnt" ) ) + (c * sizeof(INT)))) # Int  |-> (Znth c cnt_data 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) c 0 5 cnt_data )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
.

Definition solver_partial_solve_wit_7 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (score_mem: (@list (@option Z))) (cnt_data: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (c: Z) (score: Z)  (PreH1 : (0 <= ((c * n ) + i ))) (PreH2 : (((c * n ) + i ) < (5 * n ))) (PreH3 : (len <= INT_MAX)) (PreH4 : (len >= INT_MIN)) (PreH5 : (c < 5)) (PreH6 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : ((TotalLength (words_data)) <= 200000)) (PreH10 : forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101)))) (PreH11 : (((@Zlength (@list Z)) (rows)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX)))) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))))) (PreH16 : (0 <= c)) (PreH17 : (c <= 5)) (PreH18 : (((@Zlength (@option Z)) (score_mem)) = (5 * n ))) (PreH19 : (((@Zlength Z) (cnt_data)) = 5)) (PreH20 : (ScoreRowState words_data i c score_mem )) (PreH21 : (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data )),
  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
  **  (IntArray.mixed_full score (5 * n ) score_mem )
|--
  “ (0 <= ((c * n ) + i )) ”
  &&  “ (((c * n ) + i ) < (5 * n )) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (c < 5) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ forall (k : Z), forall (q : Z), (((((0 <= k) /\ (k < n)) /\ (0 <= q)) /\ (q < ((@Zlength Z) (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))))) -> ((97 <= ((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0))) /\ (((@Znth Z) (q) (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))) (0)) <= 101))) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth (@list Z)) (k) (rows) ((@nil Z))) = (c_string (((@Znth (@list Z)) (k) (words_data) ((@nil Z)))))) /\ (valid_string ((@Znth (@list Z)) (k) (words_data) ((@nil Z))) )) /\ ((string_length (((@Znth (@list Z)) (k) (words_data) ((@nil Z))))) < INT_MAX))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (len = ((@Zlength Z) (((@Znth (@list Z)) (i) (words_data) ((@nil Z)))))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 5) ”
  &&  “ (((@Zlength (@option Z)) (score_mem)) = (5 * n )) ”
  &&  “ (((@Zlength Z) (cnt_data)) = 5) ”
  &&  “ (ScoreRowState words_data i c score_mem ) ”
  &&  “ (CountPrefixState ((@Znth (@list Z)) (i) (words_data) ((@nil Z))) len cnt_data ) ”
  &&  (((score + (((c * n ) + i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i score ((c * n ) + i ) 0 (5 * n ) score_mem )
  **  (IntArray.full ( &( "cnt" ) ) 5 cnt_data )
  **  (CharPtrArray2.missing_i words n i row_ptr rows )
  **  (((words + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (len + 1 ) (c_string (((@Znth (@list Z)) (i) (words_data) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_8 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (before: (@list Z)) (block: (@list Z)) (after: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : ((TotalLength (words_data)) <= 200000)) (PreH5 : (((@Zlength (@list Z)) (rows)) = n)) (PreH6 : (0 <= c)) (PreH7 : (c < 5)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= n)) (PreH10 : (PreparedScoreTable words_data c ((@app Z) (before) (((@app Z) (block) (after)))) )) (PreH11 : (AnswerState words_data c answer )) (PreH12 : (((@Zlength Z) (before)) = (c * n ))) (PreH13 : (((@Zlength Z) (block)) = n)) (PreH14 : (((@Zlength Z) (after)) = (((5 - c ) - 1 ) * n ))) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (block)))) -> (((-200000) <= ((@Znth Z) (p) (block) (0))) /\ (((@Znth Z) (p) (block) (0)) <= 200000)))),
  (CharPtrArray2.full words n rows )
  **  (IntArray.seg score 0 (c * n ) before )
  **  (IntArray.full (score + ((c * n ) * sizeof(INT))) n block )
  **  (IntArray.seg score ((c + 1 ) * n ) (5 * n ) after )
|--
  “ (n = ((@Zlength Z) (block))) ”
  &&  “ (sizeof(INT) = sizeof(INT)) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (PreparedScoreTable words_data c ((@app Z) (before) (((@app Z) (block) (after)))) ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (((@Zlength Z) (before)) = (c * n )) ”
  &&  “ (((@Zlength Z) (block)) = n) ”
  &&  “ (((@Zlength Z) (after)) = (((5 - c ) - 1 ) * n )) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < ((@Zlength Z) (block)))) -> (((-200000) <= ((@Znth Z) (p) (block) (0))) /\ (((@Znth Z) (p) (block) (0)) <= 200000))) ”
  &&  (IntArray.full (score + ((c * n ) * sizeof(INT))) n block )
  **  (CharPtrArray2.full words n rows )
  **  (IntArray.seg score 0 (c * n ) before )
  **  (IntArray.seg score ((c + 1 ) * n ) (5 * n ) after )
.

Definition solver_partial_solve_wit_9 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : (take < n)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c < 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH15 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH16 : (0 <= take)) (PreH17 : (take <= n)) (PreH18 : (0 <= ((c * n ) + take ))) (PreH19 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH20 : (0 <= sum)) (PreH21 : (sum <= 200000)) (PreH22 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (take < n) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (((@Zlength Z) (scores)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000))) ”
  &&  “ (0 <= take) ”
  &&  “ (take <= n) ”
  &&  “ (0 <= ((c * n ) + take )) ”
  &&  “ ((take < n) -> (((c * n ) + take ) < (5 * n ))) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= 200000) ”
  &&  “ (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum ) ”
  &&  (((score + (((c * n ) + take ) * sizeof(INT)))) # Int  |-> (Znth ((c * n ) + take ) scores 0))
  **  (IntArray.missing_i score ((c * n ) + take ) 0 (5 * n ) scores )
  **  (CharPtrArray2.full words n rows )
.

Definition solver_partial_solve_wit_10 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (take: Z) (sum: Z) (score: Z)  (PreH1 : ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0)) (PreH2 : (take < n)) (PreH3 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : ((TotalLength (words_data)) <= 200000)) (PreH7 : (((@Zlength (@list Z)) (rows)) = n)) (PreH8 : (0 <= c)) (PreH9 : (c < 5)) (PreH10 : (0 <= answer)) (PreH11 : (answer <= n)) (PreH12 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH13 : (PreparedScoreTable words_data (c + 1 ) scores )) (PreH14 : (AnswerState words_data c answer )) (PreH15 : (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) )) (PreH16 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))) (PreH17 : (0 <= take)) (PreH18 : (take <= n)) (PreH19 : (0 <= ((c * n ) + take ))) (PreH20 : ((take < n) -> (((c * n ) + take ) < (5 * n )))) (PreH21 : (0 <= sum)) (PreH22 : (sum <= 200000)) (PreH23 : (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum )),
  (IntArray.full score (5 * n ) scores )
  **  (CharPtrArray2.full words n rows )
|--
  “ ((sum + (Znth ((c * n ) + take ) scores 0) ) > 0) ”
  &&  “ (take < n) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c < 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (((@Zlength Z) (scores)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data (c + 1 ) scores ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ (decreasing ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000))) ”
  &&  “ (0 <= take) ”
  &&  “ (take <= n) ”
  &&  “ (0 <= ((c * n ) + take )) ”
  &&  “ ((take < n) -> (((c * n ) + take ) < (5 * n ))) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= 200000) ”
  &&  “ (PositivePrefixState ((@sublist Z) ((c * n )) (((c + 1 ) * n )) (scores)) take sum ) ”
  &&  (((score + (((c * n ) + take ) * sizeof(INT)))) # Int  |-> (Znth ((c * n ) + take ) scores 0))
  **  (IntArray.missing_i score ((c * n ) + take ) 0 (5 * n ) scores )
  **  (CharPtrArray2.full words n rows )
.

Definition solver_partial_solve_wit_11 :=
forall (words_data: (@list (@list Z))) (rows: (@list (@list Z))) (words: Z) (n: Z) (scores: (@list Z)) (c: Z) (answer: Z) (score: Z)  (PreH1 : (c >= 5)) (PreH2 : (n = ((@Zlength (@list Z)) (words_data)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : ((TotalLength (words_data)) <= 200000)) (PreH6 : (((@Zlength (@list Z)) (rows)) = n)) (PreH7 : (0 <= c)) (PreH8 : (c <= 5)) (PreH9 : (0 <= answer)) (PreH10 : (answer <= n)) (PreH11 : (((@Zlength Z) (scores)) = (5 * n ))) (PreH12 : (PreparedScoreTable words_data c scores )) (PreH13 : (AnswerState words_data c answer )) (PreH14 : forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000)))),
  (CharPtrArray2.full words n rows )
  **  (IntArray.full score (5 * n ) scores )
|--
  “ (c >= 5) ”
  &&  “ (n = ((@Zlength (@list Z)) (words_data))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ ((TotalLength (words_data)) <= 200000) ”
  &&  “ (((@Zlength (@list Z)) (rows)) = n) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= 5) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= n) ”
  &&  “ (((@Zlength Z) (scores)) = (5 * n )) ”
  &&  “ (PreparedScoreTable words_data c scores ) ”
  &&  “ (AnswerState words_data c answer ) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < (5 * n ))) -> (((-200000) <= ((@Znth Z) (p) (scores) (0))) /\ (((@Znth Z) (p) (scores) (0)) <= 200000))) ”
  &&  (IntArray.full score (5 * ((@Zlength (@list Z)) (words_data)) ) scores )
  **  (CharPtrArray2.full words n rows )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14 : solver_entail_wit_14.
Axiom proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Axiom proof_of_solver_entail_wit_16_1 : solver_entail_wit_16_1.
Axiom proof_of_solver_entail_wit_16_2 : solver_entail_wit_16_2.
Axiom proof_of_solver_entail_wit_17_1 : solver_entail_wit_17_1.
Axiom proof_of_solver_entail_wit_17_2 : solver_entail_wit_17_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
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

End VC_Correct.
