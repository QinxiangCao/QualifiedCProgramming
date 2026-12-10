From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P036_1705C_mark_and_his_unfinished_essay_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32;  * i64;  * i64; i32;  * i64;  * i8], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (text: (@list Z)),
ALL (ops: (@list (Z * Z))),
ALL (queries_data: (@list Z)),
ALL (lefts: (@list Z)),
ALL (rights: (@list Z)),
HoareFun ([ * i8; i32;  * i64;  * i64; i32;  * i64;  * i8], void)%ctype
  (fun '((_ as s), ((_ as c), ((_ as l), ((_ as r), ((_ as q), ((_ as queries), (_ as answers))))))) =>
  (“ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0)))) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )))
  (fun '((_ as s), ((_ as c), ((_ as l), ((_ as r), ((_ as q), ((_ as queries), (_ as answers))))))) (_ : unit) =>
  (EX (out: (@list Z)) ,
  “ (Spec text ops queries_data out ) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.full answers q out )))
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
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = (string_length (text)))) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (store_string s text )
  **  ((( &( "length" ) )) # Int64  |-> retval)
  **  (Int64Array.undef_full ( &( "before" ) ) 40 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) )) ”
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) )) ”
).

Definition solver_safety_wit_2_split_goal_1 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_2_split_goal_2 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((INT64_MIN) <= (length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) )) ”
.

Definition solver_safety_wit_3 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth i rights 0) - (Znth i lefts 0) ) + 1 )) ”
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth i rights 0) - (Znth i lefts 0) ) + 1 )) ”
).

Definition solver_safety_wit_3_split_goal_1 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_3_split_goal_2 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((INT64_MIN) <= (((Znth i rights 0) - (Znth i lefts 0) ) + 1 )) ”
.

Definition solver_safety_wit_4 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (((Znth i rights 0) - (Znth i lefts 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i rights 0) - (Znth i lefts 0) )) ”
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (((Znth i rights 0) - (Znth i lefts 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i rights 0) - (Znth i lefts 0) )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (((Znth i rights 0) - (Znth i lefts 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((INT64_MIN) <= ((Znth i rights 0) - (Znth i lefts 0) )) ”
.

Definition solver_safety_wit_5 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> (length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ))
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "length" ) )) # Int64  |-> (length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ))
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
  **  (Int64Array.seg ( &( "before" ) ) 0 i before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) i 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_9 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out )),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "k" ) )) # Int64  |-> (Znth z queries_data 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((c - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c - 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out )),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "k" ) )) # Int64  |-> (Znth z queries_data 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (CopyPasteStates text ops states )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH15 : (StateLengthsPrefix states c before_data )) (PreH16 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH17 : (0 <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out )) (PreH20 : ((-1) <= i)) (PreH21 : (i < c)) (PreH22 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH23 : (1 <= k)) (PreH24 : (k <= (200000 * (Z.pow (2) (40)) ))),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 )) ”
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 )) ”
).

Definition solver_safety_wit_12_split_goal_1 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_12_split_goal_2 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((INT64_MIN) <= ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 )) ”
.

Definition solver_safety_wit_13 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) )) ”
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) )) ”
).

Definition solver_safety_wit_13_split_goal_1 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_13_split_goal_2 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((INT64_MIN) <= (((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) )) ”
.

Definition solver_safety_wit_14 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.full l c lefts )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (((Znth i lefts 0) + k ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i lefts 0) + k )) ”
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.full l c lefts )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (((Znth i lefts 0) + k ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i lefts 0) + k )) ”
).

Definition solver_safety_wit_14_split_goal_1 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.full l c lefts )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (((Znth i lefts 0) + k ) <= INT64_MAX) ”
.

Definition solver_safety_wit_14_split_goal_2 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.full l c lefts )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((INT64_MIN) <= ((Znth i lefts 0) + k )) ”
.

Definition solver_safety_wit_15 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ))
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ))
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k <= (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_19 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k <= (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (CopyPasteStates text ops states )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH15 : (StateLengthsPrefix states c before_data )) (PreH16 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH17 : (0 <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out )) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Z) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((k - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (k - 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (CopyPasteStates text ops states )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH15 : (StateLengthsPrefix states c before_data )) (PreH16 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH17 : (0 <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out )) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Z) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (CopyPasteStates text ops states )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH15 : (StateLengthsPrefix states c before_data )) (PreH16 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH17 : (0 <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out )) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Z) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) )),
  (CharArray.seg answers 0 (z + 1 ) ((@app Z) (out) (((@cons Z) ((Znth (k - 1 ) (c_string (text)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg answers (z + 1 ) q )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ ((z + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (CopyPasteStates text ops states )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH15 : (StateLengthsPrefix states c before_data )) (PreH16 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH17 : (0 <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out )) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Z) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) )),
  (CharArray.seg answers 0 (z + 1 ) ((@app Z) (out) (((@cons Z) ((Znth (k - 1 ) (c_string (text)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg answers (z + 1 ) q )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  ((( &( "length" ) )) # Int64  |-> length)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (retval: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (retval = (string_length (text)))) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0))))),
  (store_string s text )
  **  (Int64Array.undef_full ( &( "before" ) ) 40 )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  EX (states: (@list (@list Z)))  (before_data: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= c) ”
  &&  “ (retval = ((@Zlength Z) ((Znth 0 states inhabitant)))) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= (200000 * (Z.pow (2) (40)) )) ”
  &&  “ (StateLengthsPrefix states 0 before_data ) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
  **  (Int64Array.seg ( &( "before" ) ) 0 0 before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) 0 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (retval: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (retval = (string_length (text)))) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0))))),
  TT && emp 
|--
  EX (states: (@list (@list Z))) ,
  “ (CopyPasteStates text ops states ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ ((string_length (text)) = ((@Zlength Z) ((Znth 0 states inhabitant)))) ”
  &&  “ (1 <= (string_length (text))) ”
  &&  “ ((string_length (text)) <= (200000 * (Z.pow (2) (40)) )) ”
  &&  “ (StateLengthsPrefix states 0 (@nil Z) ) ”
  &&  emp
).

Definition solver_entail_wit_2 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  EX (states_2: (@list (@list Z)))  (before_data_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= c) ”
  &&  “ ((length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ) = ((@Zlength Z) ((Znth (i + 1 ) states_2 inhabitant)))) ”
  &&  “ (1 <= (length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) )) ”
  &&  “ ((length + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ) <= (200000 * (Z.pow (2) (40)) )) ”
  &&  “ (StateLengthsPrefix states_2 (i + 1 ) before_data_2 ) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) before_data_2 )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  TT && emp 
|--
  EX (states_2: (@list (@list Z))) ,
  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ ((((@Zlength Z) ((Znth i states inhabitant))) + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ) = ((@Zlength Z) ((Znth (i + 1 ) states_2 inhabitant)))) ”
  &&  “ (1 <= (((@Zlength Z) ((Znth i states inhabitant))) + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) )) ”
  &&  “ ((((@Zlength Z) ((Znth i states inhabitant))) + (((Znth i rights 0) - (Znth i lefts 0) ) + 1 ) ) <= (200000 * (Z.pow (2) (40)) )) ”
  &&  “ (StateLengthsPrefix states_2 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (((@Zlength Z) ((Znth i states inhabitant)))) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_3 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
  **  (Int64Array.seg ( &( "before" ) ) 0 i before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) i 40 )
|--
  EX (states_2: (@list (@list Z)))  (before_data_2: (@list Z))  (out: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states_2 c before_data_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= q) ”
  &&  “ (AnswerPrefix text ops queries_data 0 out ) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 0 out )
  **  (CharArray.undef_seg answers 0 q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data_2 )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.seg ( &( "before" ) ) 0 i before_data )
|--
  EX (states_2: (@list (@list Z)))  (before_data_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states_2 c before_data_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= q) ”
  &&  “ (AnswerPrefix text ops queries_data 0 (@nil Z) ) ”
  &&  (Int64Array.seg ( &( "before" ) ) 0 c before_data_2 )
).

Definition solver_entail_wit_4 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out )),
  (Int64Array.full queries q queries_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  EX (states_2: (@list (@list Z)))  (before_data_2: (@list Z))  (out_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states_2 c before_data_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < q) ”
  &&  “ (AnswerPrefix text ops queries_data z out_2 ) ”
  &&  “ ((-1) <= (c - 1 )) ”
  &&  “ ((c - 1 ) < c) ”
  &&  “ (BacktrackedPosition states_2 (Znth z queries_data 0) (c - 1 ) (Znth z queries_data 0) ) ”
  &&  “ (1 <= (Znth z queries_data 0)) ”
  &&  “ ((Znth z queries_data 0) <= (200000 * (Z.pow (2) (40)) )) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out_2 )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data_2 )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out )),
  TT && emp 
|--
  EX (states_2: (@list (@list Z))) ,
  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (StateLengthsPrefix states_2 ((@Zlength (Z * Z)) (ops)) before_data ) ”
  &&  “ (((@Zlength Z) ((Znth c states inhabitant))) = ((@Zlength Z) ((Znth ((@Zlength (Z * Z)) (ops)) states_2 inhabitant)))) ”
  &&  “ ((-1) <= (((@Zlength (Z * Z)) (ops)) - 1 )) ”
  &&  “ ((((@Zlength (Z * Z)) (ops)) - 1 ) < ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (BacktrackedPosition states_2 (Znth z queries_data 0) (((@Zlength (Z * Z)) (ops)) - 1 ) (Znth z queries_data 0) ) ”
  &&  “ (1 <= (Znth z queries_data 0)) ”
  &&  “ ((Znth z queries_data 0) <= (200000 * (Z.pow (2) (40)) )) ”
  &&  emp
).

Definition solver_entail_wit_5 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z < q)) (PreH20 : (AnswerPrefix text ops queries_data z out )) (PreH21 : ((-1) <= i)) (PreH22 : (i < c)) (PreH23 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH24 : (1 <= k)) (PreH25 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  EX (states_2: (@list (@list Z)))  (before_data_2: (@list Z))  (out_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states_2 c before_data_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < q) ”
  &&  “ (AnswerPrefix text ops queries_data z out_2 ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (text))) ”
  &&  “ (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) ) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out_2 )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data_2 )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z < q)) (PreH20 : (AnswerPrefix text ops queries_data z out )) (PreH21 : ((-1) <= i)) (PreH22 : (i < c)) (PreH23 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH24 : (1 <= k)) (PreH25 : (k <= (200000 * (Z.pow (2) (40)) ))),
  TT && emp 
|--
  EX (states_2: (@list (@list Z))) ,
  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (StateLengthsPrefix states_2 ((@Zlength (Z * Z)) (ops)) before_data ) ”
  &&  “ (((@Zlength Z) ((Znth c states inhabitant))) = ((@Zlength Z) ((Znth ((@Zlength (Z * Z)) (ops)) states_2 inhabitant)))) ”
  &&  “ (k <= ((@Zlength Z) (text))) ”
  &&  “ (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) ) ”
  &&  emp
).

Definition solver_entail_wit_6_1 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  EX (states_2: (@list (@list Z)))  (before_data_2: (@list Z))  (out_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states_2 c before_data_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < q) ”
  &&  “ (AnswerPrefix text ops queries_data z out_2 ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < c) ”
  &&  “ (BacktrackedPosition states_2 (Znth z queries_data 0) (i - 1 ) ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ) ) ”
  &&  “ (1 <= ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 )) ”
  &&  “ (((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ) <= (200000 * (Z.pow (2) (40)) )) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out_2 )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data_2 )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  TT && emp 
|--
  EX (states_2: (@list (@list Z))) ,
  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (StateLengthsPrefix states_2 ((@Zlength (Z * Z)) (ops)) before_data ) ”
  &&  “ (((@Zlength Z) ((Znth c states inhabitant))) = ((@Zlength Z) ((Znth ((@Zlength (Z * Z)) (ops)) states_2 inhabitant)))) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (BacktrackedPosition states_2 (Znth z queries_data 0) (i - 1 ) ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ) ) ”
  &&  “ (1 <= ((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 )) ”
  &&  “ (((((Znth i lefts 0) + k ) - (Znth (i - 0 ) before_data 0) ) - 1 ) <= (200000 * (Z.pow (2) (40)) )) ”
  &&  emp
).

Definition solver_entail_wit_6_2 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k <= (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  EX (states_2: (@list (@list Z)))  (before_data_2: (@list Z))  (out_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states_2 c before_data_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < q) ”
  &&  “ (AnswerPrefix text ops queries_data z out_2 ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < c) ”
  &&  “ (BacktrackedPosition states_2 (Znth z queries_data 0) (i - 1 ) k ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= (200000 * (Z.pow (2) (40)) )) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out_2 )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data_2 )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k <= (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  TT && emp 
|--
  EX (states_2: (@list (@list Z))) ,
  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (StateLengthsPrefix states_2 ((@Zlength (Z * Z)) (ops)) before_data ) ”
  &&  “ (((@Zlength Z) ((Znth c states inhabitant))) = ((@Zlength Z) ((Znth ((@Zlength (Z * Z)) (ops)) states_2 inhabitant)))) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (BacktrackedPosition states_2 (Znth z queries_data 0) (i - 1 ) k ) ”
  &&  emp
).

Definition solver_entail_wit_7 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (CopyPasteStates text ops states )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH15 : (StateLengthsPrefix states c before_data )) (PreH16 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH17 : (0 <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out )) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Z) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) )),
  (CharArray.seg answers 0 (z + 1 ) ((@app Z) (out) (((@cons Z) ((Znth (k - 1 ) (c_string (text)) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg answers (z + 1 ) q )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  EX (states_2: (@list (@list Z)))  (before_data_2: (@list Z))  (out_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states_2 c before_data_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (0 <= (z + 1 )) ”
  &&  “ ((z + 1 ) <= q) ”
  &&  “ (AnswerPrefix text ops queries_data (z + 1 ) out_2 ) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 (z + 1 ) out_2 )
  **  (CharArray.undef_seg answers (z + 1 ) q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data_2 )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (CopyPasteStates text ops states )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH15 : (StateLengthsPrefix states c before_data )) (PreH16 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH17 : (0 <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out )) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Z) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) )),
  TT && emp 
|--
  EX (states_2: (@list (@list Z))) ,
  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (StateLengthsPrefix states_2 ((@Zlength (Z * Z)) (ops)) before_data ) ”
  &&  “ (((@Zlength Z) ((Znth c states inhabitant))) = ((@Zlength Z) ((Znth ((@Zlength (Z * Z)) (ops)) states_2 inhabitant)))) ”
  &&  “ (0 <= (z + 1 )) ”
  &&  “ ((z + 1 ) <= ((@Zlength Z) (queries_data))) ”
  &&  “ (AnswerPrefix text ops queries_data (z + 1 ) ((@app Z) (out) (((@cons Z) ((Znth (k - 1 ) (c_string (text)) 0)) ((@nil Z))))) ) ”
  &&  emp
).

Definition solver_entail_wit_8 :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (z >= q)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out )),
  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  EX (states_2: (@list (@list Z)))  (out_2: (@list Z)) ,
  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (Spec text ops queries_data out_2 ) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.full answers q out_2 )
  **  (Int64Array.undef_full ( &( "before" ) ) 40 )
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (c: Z) (q: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (z >= q)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out )),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  EX (states_2: (@list (@list Z))) ,
  “ (CopyPasteStates text ops states_2 ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states_2 inhabitant)))) ”
  &&  “ (Spec text ops queries_data out ) ”
  &&  (Int64Array.undef_full ( &( "before" ) ) 40 )
).

Definition solver_return_wit_1 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (out: (@list Z)) (length: Z)  `(Inhabited (@list Z)) (PreH1 : (CopyPasteStates text ops states )) (PreH2 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH3 : (Spec text ops queries_data out )),
  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.full answers q out )
|--
  EX (out_2: (@list Z)) ,
  “ (Spec text ops queries_data out_2 ) ”
  &&  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.full answers q out_2 )
.

Definition solver_partial_solve_wit_1_pure :=
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH10 : (q = ((@Zlength Z) (queries_data)))) (PreH11 : (((@Zlength Z) (lefts)) = c)) (PreH12 : (((@Zlength Z) (rights)) = c)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0))))),
  ((( &( "length" ) )) # Int64  |->_)
  **  (Int64Array.undef_full ( &( "before" ) ) 40 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((string_length (text)) < INT_MAX) ”
  &&  “ (valid_string text ) ”
) \/
(
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z)  `(Inhabited (Z * Z)) (PreH1 : (q <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (c >= INT_MIN)) (PreH5 : (1 <= ((@Zlength Z) (text)))) (PreH6 : (((@Zlength Z) (text)) <= 200000)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH8 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH9 : (1 <= ((@Zlength Z) (queries_data)))) (PreH10 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH12 : (Pre text ops queries_data )) (PreH13 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH14 : (q = ((@Zlength Z) (queries_data)))) (PreH15 : (((@Zlength Z) (lefts)) = c)) (PreH16 : (((@Zlength Z) (rights)) = c)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0))))),
  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "length" ) )) # Int64  |->_)
  **  (Int64Array.undef_full ( &( "before" ) ) 40 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (valid_string text ) ”
  &&  “ ((string_length (text)) < INT_MAX) ”
).

Definition solver_partial_solve_wit_1_pure_split_goal_1 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z)  `(Inhabited (Z * Z)) (PreH1 : (q <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (c >= INT_MIN)) (PreH5 : (1 <= ((@Zlength Z) (text)))) (PreH6 : (((@Zlength Z) (text)) <= 200000)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH8 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH9 : (1 <= ((@Zlength Z) (queries_data)))) (PreH10 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH12 : (Pre text ops queries_data )) (PreH13 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH14 : (q = ((@Zlength Z) (queries_data)))) (PreH15 : (((@Zlength Z) (lefts)) = c)) (PreH16 : (((@Zlength Z) (rights)) = c)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0))))),
  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "length" ) )) # Int64  |->_)
  **  (Int64Array.undef_full ( &( "before" ) ) 40 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (valid_string text ) ”
.

Definition solver_partial_solve_wit_1_pure_split_goal_2 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z)  `(Inhabited (Z * Z)) (PreH1 : (q <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (q >= INT_MIN)) (PreH4 : (c >= INT_MIN)) (PreH5 : (1 <= ((@Zlength Z) (text)))) (PreH6 : (((@Zlength Z) (text)) <= 200000)) (PreH7 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH8 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH9 : (1 <= ((@Zlength Z) (queries_data)))) (PreH10 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH11 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH12 : (Pre text ops queries_data )) (PreH13 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH14 : (q = ((@Zlength Z) (queries_data)))) (PreH15 : (((@Zlength Z) (lefts)) = c)) (PreH16 : (((@Zlength Z) (rights)) = c)) (PreH17 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0))))),
  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  ((( &( "length" ) )) # Int64  |->_)
  **  (Int64Array.undef_full ( &( "before" ) ) 40 )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  ((( &( "r" ) )) # Ptr  |-> r)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "queries" ) )) # Ptr  |-> queries)
  **  ((( &( "answers" ) )) # Ptr  |-> answers)
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ ((string_length (text)) < INT_MAX) ”
.

Definition solver_partial_solve_wit_1_aux :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH10 : (q = ((@Zlength Z) (queries_data)))) (PreH11 : (((@Zlength Z) (lefts)) = c)) (PreH12 : (((@Zlength Z) (rights)) = c)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0))))),
  (Int64Array.undef_full ( &( "before" ) ) 40 )
  **  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (valid_string text ) ”
  &&  “ ((string_length (text)) < INT_MAX) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> ((97 <= (Znth i text 0)) /\ ((Znth i text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < c)) -> ((((@fst Z Z) ((Znth i ops inhabitant))) = (Znth i lefts 0)) /\ (((@snd Z Z) ((Znth i ops inhabitant))) = (Znth i rights 0)))) ”
  &&  (store_string s text )
  **  (Int64Array.undef_full ( &( "before" ) ) 40 )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
.

Definition solver_partial_solve_wit_1 := solver_partial_solve_wit_1_pure -> solver_partial_solve_wit_1_aux.

Definition solver_partial_solve_wit_2 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
  **  (Int64Array.seg ( &( "before" ) ) 0 i before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) i 40 )
|--
  “ (i < c) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= c) ”
  &&  “ (length = ((@Zlength Z) ((Znth i states inhabitant)))) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= (200000 * (Z.pow (2) (40)) )) ”
  &&  “ (StateLengthsPrefix states i before_data ) ”
  &&  (((( &( "before" ) ) + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
  **  (Int64Array.seg ( &( "before" ) ) 0 i before_data )
.

Definition solver_partial_solve_wit_3 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (i < c) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= c) ”
  &&  “ (length = ((@Zlength Z) ((Znth i states inhabitant)))) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= (200000 * (Z.pow (2) (40)) )) ”
  &&  “ (StateLengthsPrefix states i before_data ) ”
  &&  (((r + (i * sizeof(INT64)))) # Int64  |-> (Znth i rights 0))
  **  (Int64Array.missing_i r i 0 c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
.

Definition solver_partial_solve_wit_4 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (i: Z) (length: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i < c)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (0 <= i)) (PreH17 : (i <= c)) (PreH18 : (length = ((@Zlength Z) ((Znth i states inhabitant))))) (PreH19 : (1 <= length)) (PreH20 : (length <= (200000 * (Z.pow (2) (40)) ))) (PreH21 : (StateLengthsPrefix states i before_data )),
  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
|--
  “ (i < c) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= c) ”
  &&  “ (length = ((@Zlength Z) ((Znth i states inhabitant)))) ”
  &&  “ (1 <= length) ”
  &&  “ (length <= (200000 * (Z.pow (2) (40)) )) ”
  &&  “ (StateLengthsPrefix states i before_data ) ”
  &&  (((l + (i * sizeof(INT64)))) # Int64  |-> (Znth i lefts 0))
  **  (Int64Array.missing_i l i 0 c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.seg ( &( "before" ) ) 0 (i + 1 ) ((@app Z) (before_data) (((@cons Z) (length) ((@nil Z))))) )
  **  (Int64Array.undef_seg ( &( "before" ) ) (i + 1 ) 40 )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.undef_full answers q )
.

Definition solver_partial_solve_wit_5 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (z < q)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z <= q)) (PreH20 : (AnswerPrefix text ops queries_data z out )),
  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (z < q) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states c before_data ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= q) ”
  &&  “ (AnswerPrefix text ops queries_data z out ) ”
  &&  (((queries + (z * sizeof(INT64)))) # Int64  |-> (Znth z queries_data 0))
  **  (Int64Array.missing_i queries z 0 q queries_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
.

Definition solver_partial_solve_wit_6 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (i >= 0)) (PreH2 : (1 <= ((@Zlength Z) (text)))) (PreH3 : (((@Zlength Z) (text)) <= 200000)) (PreH4 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH5 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH6 : (1 <= ((@Zlength Z) (queries_data)))) (PreH7 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH9 : (Pre text ops queries_data )) (PreH10 : (CopyPasteStates text ops states )) (PreH11 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH12 : (q = ((@Zlength Z) (queries_data)))) (PreH13 : (((@Zlength Z) (lefts)) = c)) (PreH14 : (((@Zlength Z) (rights)) = c)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH16 : (StateLengthsPrefix states c before_data )) (PreH17 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH18 : (0 <= z)) (PreH19 : (z < q)) (PreH20 : (AnswerPrefix text ops queries_data z out )) (PreH21 : ((-1) <= i)) (PreH22 : (i < c)) (PreH23 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH24 : (1 <= k)) (PreH25 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (i >= 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states c before_data ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < q) ”
  &&  “ (AnswerPrefix text ops queries_data z out ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < c) ”
  &&  “ (BacktrackedPosition states (Znth z queries_data 0) i k ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= (200000 * (Z.pow (2) (40)) )) ”
  &&  (((( &( "before" ) ) + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) before_data 0))
  **  (Int64Array.missing_i ( &( "before" ) ) i 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
.

Definition solver_partial_solve_wit_7 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (k > (Znth (i - 0 ) before_data 0)) ”
  &&  “ (i >= 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states c before_data ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < q) ”
  &&  “ (AnswerPrefix text ops queries_data z out ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < c) ”
  &&  “ (BacktrackedPosition states (Znth z queries_data 0) i k ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= (200000 * (Z.pow (2) (40)) )) ”
  &&  (((l + (i * sizeof(INT64)))) # Int64  |-> (Znth i lefts 0))
  **  (Int64Array.missing_i l i 0 c lefts )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
.

Definition solver_partial_solve_wit_8 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (i: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (k > (Znth (i - 0 ) before_data 0))) (PreH2 : (i >= 0)) (PreH3 : (1 <= ((@Zlength Z) (text)))) (PreH4 : (((@Zlength Z) (text)) <= 200000)) (PreH5 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH6 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH7 : (1 <= ((@Zlength Z) (queries_data)))) (PreH8 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH10 : (Pre text ops queries_data )) (PreH11 : (CopyPasteStates text ops states )) (PreH12 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH13 : (q = ((@Zlength Z) (queries_data)))) (PreH14 : (((@Zlength Z) (lefts)) = c)) (PreH15 : (((@Zlength Z) (rights)) = c)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH17 : (StateLengthsPrefix states c before_data )) (PreH18 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH19 : (0 <= z)) (PreH20 : (z < q)) (PreH21 : (AnswerPrefix text ops queries_data z out )) (PreH22 : ((-1) <= i)) (PreH23 : (i < c)) (PreH24 : (BacktrackedPosition states (Znth z queries_data 0) i k )) (PreH25 : (1 <= k)) (PreH26 : (k <= (200000 * (Z.pow (2) (40)) ))),
  (Int64Array.full l c lefts )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (k > (Znth (i - 0 ) before_data 0)) ”
  &&  “ (i >= 0) ”
  &&  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states c before_data ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < q) ”
  &&  “ (AnswerPrefix text ops queries_data z out ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < c) ”
  &&  “ (BacktrackedPosition states (Znth z queries_data 0) i k ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= (200000 * (Z.pow (2) (40)) )) ”
  &&  (((( &( "before" ) ) + (i * sizeof(INT64)))) # Int64  |-> (Znth (i - 0 ) before_data 0))
  **  (Int64Array.missing_i ( &( "before" ) ) i 0 c before_data )
  **  (Int64Array.full l c lefts )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
.

Definition solver_partial_solve_wit_9 :=
forall (text: (@list Z)) (ops: (@list (Z * Z))) (queries_data: (@list Z)) (lefts: (@list Z)) (rights: (@list Z)) (s: Z) (c: Z) (l: Z) (r: Z) (q: Z) (queries: Z) (answers: Z) (states: (@list (@list Z))) (before_data: (@list Z)) (out: (@list Z)) (length: Z) (z: Z) (k: Z)  `(Inhabited (Z * Z)) `(Inhabited (@list Z)) (PreH1 : (1 <= ((@Zlength Z) (text)))) (PreH2 : (((@Zlength Z) (text)) <= 200000)) (PreH3 : (1 <= ((@Zlength (Z * Z)) (ops)))) (PreH4 : (((@Zlength (Z * Z)) (ops)) <= 40)) (PreH5 : (1 <= ((@Zlength Z) (queries_data)))) (PreH6 : (((@Zlength Z) (queries_data)) <= 10000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122)))) (PreH8 : (Pre text ops queries_data )) (PreH9 : (CopyPasteStates text ops states )) (PreH10 : (c = ((@Zlength (Z * Z)) (ops)))) (PreH11 : (q = ((@Zlength Z) (queries_data)))) (PreH12 : (((@Zlength Z) (lefts)) = c)) (PreH13 : (((@Zlength Z) (rights)) = c)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0))))) (PreH15 : (StateLengthsPrefix states c before_data )) (PreH16 : (length = ((@Zlength Z) ((Znth c states inhabitant))))) (PreH17 : (0 <= z)) (PreH18 : (z < q)) (PreH19 : (AnswerPrefix text ops queries_data z out )) (PreH20 : (1 <= k)) (PreH21 : (k <= ((@Zlength Z) (text)))) (PreH22 : (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) )),
  (store_string s text )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (CharArray.undef_seg answers z q )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
|--
  “ (1 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) <= 200000) ”
  &&  “ (1 <= ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (((@Zlength (Z * Z)) (ops)) <= 40) ”
  &&  “ (1 <= ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (queries_data)) <= 10000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (text)))) -> ((97 <= (Znth j text 0)) /\ ((Znth j text 0) <= 122))) ”
  &&  “ (Pre text ops queries_data ) ”
  &&  “ (CopyPasteStates text ops states ) ”
  &&  “ (c = ((@Zlength (Z * Z)) (ops))) ”
  &&  “ (q = ((@Zlength Z) (queries_data))) ”
  &&  “ (((@Zlength Z) (lefts)) = c) ”
  &&  “ (((@Zlength Z) (rights)) = c) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < c)) -> ((((@fst Z Z) ((Znth j ops inhabitant))) = (Znth j lefts 0)) /\ (((@snd Z Z) ((Znth j ops inhabitant))) = (Znth j rights 0)))) ”
  &&  “ (StateLengthsPrefix states c before_data ) ”
  &&  “ (length = ((@Zlength Z) ((Znth c states inhabitant)))) ”
  &&  “ (0 <= z) ”
  &&  “ (z < q) ”
  &&  “ (AnswerPrefix text ops queries_data z out ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= ((@Zlength Z) (text))) ”
  &&  “ (FinalCharacter text ops (Znth z queries_data 0) (Znth (k - 1 ) text 0) ) ”
  &&  (((answers + (z * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg answers (z + 1 ) q )
  **  (CharArray.full s ((string_length (text)) + 1 ) (c_string (text)) )
  **  (Int64Array.full l c lefts )
  **  (Int64Array.full r c rights )
  **  (Int64Array.full queries q queries_data )
  **  (CharArray.seg answers 0 z out )
  **  (Int64Array.seg ( &( "before" ) ) 0 c before_data )
  **  (Int64Array.undef_seg ( &( "before" ) ) c 40 )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.

End VC_Correct.
