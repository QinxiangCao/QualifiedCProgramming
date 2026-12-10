From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P018_1146B_hate_a_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (given_data: (@list Z)),
HoareFun ([ * i8;  * i8], i32)%ctype
  (fun '((_ as given), (_ as out)) =>
  (“ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth i given_data 0)) /\ ((Znth i given_data 0) <= 122))) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 100005 )))
  (fun '((_ as given), (_ as out)) retval =>
(orp
  (EX (result: (@list Z)) ,
  “ (retval = 1) ”
  &&  “ (Spec given_data ((@Some (@list Z)) (result)) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (result)) + 1 ) ((@app Z) (result) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (result)) + 1 ) 100005 ))
  (“ (retval = 0) ”
  &&  “ (Spec given_data (@None (@list Z)) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 ))))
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
forall (given_data: (@list Z)) (given: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (given_data)))) (PreH2 : (1 <= ((@Zlength Z) (given_data)))) (PreH3 : (((@Zlength Z) (given_data)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH5 : (valid_string given_data )) (PreH6 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH7 : ((string_length (given_data)) < INT_MAX)),
  ((( &( "k" ) )) # Int  |->_)
  **  (store_string out given_data )
  **  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (given_data)))) (PreH2 : (1 <= ((@Zlength Z) (given_data)))) (PreH3 : (((@Zlength Z) (given_data)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH5 : (valid_string given_data )) (PreH6 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH7 : ((string_length (given_data)) < INT_MAX)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (store_string out given_data )
  **  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_4 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full ( &( "stripped" ) ) (k + 1 ) ((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stripped" ) ) (k + 1 ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full ( &( "stripped" ) ) (k + 1 ) ((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stripped" ) ) (k + 1 ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full ( &( "stripped" ) ) (k + 1 ) ((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stripped" ) ) (k + 1 ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full ( &( "stripped" ) ) (k + 1 ) ((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stripped" ) ) (k + 1 ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_8 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )),
  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )) (PreH13 : ((Z.land k 1) <> 0)),
  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  ((( &( "prefix" ) )) # Int  |->_)
  **  ((( &( "suffix" ) )) # Int  |-> (k ÷ 2 ))
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((n - (k ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - (k ÷ 2 ) )) ”
) \/
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  ((( &( "prefix" ) )) # Int  |->_)
  **  ((( &( "suffix" ) )) # Int  |-> (k ÷ 2 ))
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((n - (k ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - (k ÷ 2 ) )) ”
).

Definition solver_safety_wit_12_split_goal_1 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  ((( &( "prefix" ) )) # Int  |->_)
  **  ((( &( "suffix" ) )) # Int  |-> (k ÷ 2 ))
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((n - (k ÷ 2 ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_12_split_goal_2 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  ((( &( "prefix" ) )) # Int  |->_)
  **  ((( &( "suffix" ) )) # Int  |-> (k ÷ 2 ))
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((INT_MIN) <= (n - (k ÷ 2 ) )) ”
.

Definition solver_safety_wit_13 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((k <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_14 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_15 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (prefix <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_16 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (given_data)))) (PreH5 : (1 <= ((@Zlength Z) (given_data)))) (PreH6 : (((@Zlength Z) (given_data)) <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered )) (PreH12 : (0 <= suffix)) (PreH13 : (k = (2 * suffix ))) (PreH14 : (prefix = (n - suffix ))) (PreH15 : (0 <= prefix)) (PreH16 : (prefix <= n)) (PreH17 : (prefix <= i)) (PreH18 : (i <= n)) (PreH19 : (NoAInterval given_data prefix i )),
  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_17 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (prefix <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (prefix <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (prefix <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data prefix i )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i < suffix)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (NoAInterval given_data prefix n )) (PreH16 : (0 <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((prefix + i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (prefix + i )) ”
.

Definition solver_safety_wit_21 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : ((Znth i filtered 0) <> (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH3 : (i < suffix)) (PreH4 : (n = ((@Zlength Z) (given_data)))) (PreH5 : (1 <= ((@Zlength Z) (given_data)))) (PreH6 : (((@Zlength Z) (given_data)) <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered )) (PreH12 : (0 <= suffix)) (PreH13 : (k = (2 * suffix ))) (PreH14 : (prefix = (n - suffix ))) (PreH15 : (0 <= prefix)) (PreH16 : (prefix <= n)) (PreH17 : (NoAInterval given_data prefix n )) (PreH18 : (0 <= i)) (PreH19 : (i <= suffix)) (PreH20 : (MatchedSuffixPrefix filtered given_data prefix i )),
  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i >= suffix)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (NoAInterval given_data prefix n )) (PreH16 : (0 <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data prefix i )),
  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i filtered 0) = (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i filtered 0) = (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : (i >= suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@replace_Znth Z) (prefix) (0) (((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))))) )
  **  ((( &( "given" ) )) # Ptr  |-> given)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "prefix" ) )) # Int  |-> prefix)
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (given_data)))) (PreH2 : (((@Zlength Z) (given_data)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth i given_data 0)) /\ ((Znth i given_data 0) <= 122)))),
  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 100005 )
|--
  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (valid_string given_data ) ”
  &&  “ ((string_length (given_data)) = ((@Zlength Z) (given_data))) ”
  &&  “ ((string_length (given_data)) < INT_MAX) ”
  &&  (store_string given given_data )
  **  (CharArray.undef_full out ((string_length (given_data)) + 1 ) )
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
) \/
(
forall (given_data: (@list Z)) (given: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (given_data)))) (PreH2 : (((@Zlength Z) (given_data)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth i given_data 0)) /\ ((Znth i given_data 0) <= 122)))),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 100005 )
|--
  “ ((string_length (given_data)) < INT_MAX) ”
  &&  “ ((string_length (given_data)) = ((@Zlength Z) (given_data))) ”
  &&  “ (valid_string given_data ) ”
  &&  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  (CharArray.undef_full out ((string_length (given_data)) + 1 ) )
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (given_data: (@list Z)) (given: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (given_data)))) (PreH2 : (((@Zlength Z) (given_data)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth i given_data 0)) /\ ((Znth i given_data 0) <= 122)))),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 100005 )
|--
  “ ((string_length (given_data)) < INT_MAX) ”
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (given_data: (@list Z)) (given: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (given_data)))) (PreH2 : (((@Zlength Z) (given_data)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth i given_data 0)) /\ ((Znth i given_data 0) <= 122)))),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 100005 )
|--
  “ ((string_length (given_data)) = ((@Zlength Z) (given_data))) ”
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (given_data: (@list Z)) (given: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (given_data)))) (PreH2 : (((@Zlength Z) (given_data)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth i given_data 0)) /\ ((Znth i given_data 0) <= 122)))),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 100005 )
|--
  “ (valid_string given_data ) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (given_data: (@list Z)) (given: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (given_data)))) (PreH2 : (((@Zlength Z) (given_data)) <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth i given_data 0)) /\ ((Znth i given_data 0) <= 122)))),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_full out 100005 )
|--
  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  (CharArray.undef_full out ((string_length (given_data)) + 1 ) )
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
.

Definition solver_entail_wit_2 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (given_data)))) (PreH2 : (1 <= ((@Zlength Z) (given_data)))) (PreH3 : (((@Zlength Z) (given_data)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH5 : (valid_string given_data )) (PreH6 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH7 : ((string_length (given_data)) < INT_MAX)),
  (store_string out given_data )
  **  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
|--
  EX (filtered: (@list Z)) ,
  “ (retval = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data 0 filtered ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) 0 filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) 0 100005 )
) \/
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (given_data)))) (PreH2 : (1 <= ((@Zlength Z) (given_data)))) (PreH3 : (((@Zlength Z) (given_data)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH5 : (valid_string given_data )) (PreH6 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH7 : ((string_length (given_data)) < INT_MAX)),
  (CharArray.full out ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
|--
  “ (FilteredPrefix given_data 0 (@nil Z) ) ”
  &&  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (given_data)))) (PreH2 : (1 <= ((@Zlength Z) (given_data)))) (PreH3 : (((@Zlength Z) (given_data)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH5 : (valid_string given_data )) (PreH6 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH7 : ((string_length (given_data)) < INT_MAX)),
  (CharArray.full out ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
|--
  “ (FilteredPrefix given_data 0 (@nil Z) ) ”
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (given_data)))) (PreH2 : (1 <= ((@Zlength Z) (given_data)))) (PreH3 : (((@Zlength Z) (given_data)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH5 : (valid_string given_data )) (PreH6 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH7 : ((string_length (given_data)) < INT_MAX)),
  (CharArray.full out ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
|--
  “ (0 = ((@Zlength Z) ((@nil Z)))) ”
.

Definition solver_entail_wit_2_split_goal_spatial :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (retval: Z)  (PreH1 : (retval = (string_length (given_data)))) (PreH2 : (1 <= ((@Zlength Z) (given_data)))) (PreH3 : (((@Zlength Z) (given_data)) <= 100000)) (PreH4 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH5 : (valid_string given_data )) (PreH6 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH7 : ((string_length (given_data)) < INT_MAX)),
  (CharArray.full out ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
|--
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_entail_wit_3_1 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full ( &( "stripped" ) ) (k + 1 ) ((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg ( &( "stripped" ) ) (k + 1 ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= (i + 1 )) ”
  &&  “ ((k + 1 ) = ((@Zlength Z) (filtered_2))) ”
  &&  “ (FilteredPrefix given_data (i + 1 ) filtered_2 ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) (k + 1 ) filtered_2 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) (k + 1 ) 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  TT && emp 
|--
  “ (FilteredPrefix given_data (i + 1 ) ((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) ) ”
  &&  “ ((k + 1 ) = ((@Zlength Z) (((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (FilteredPrefix given_data (i + 1 ) ((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))) )
.

Definition solver_entail_wit_3_1_split_goal_2 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  ((k + 1 ) = ((@Zlength Z) (((@app Z) (filtered) (((@cons Z) ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ((@nil Z))))))))
.

Definition solver_entail_wit_3_2 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= (i + 1 )) ”
  &&  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  “ (FilteredPrefix given_data (i + 1 ) filtered_2 ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered_2 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  TT && emp 
|--
  “ (FilteredPrefix given_data (i + 1 ) filtered ) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (FilteredPrefix given_data (i + 1 ) filtered )
.

Definition solver_entail_wit_4 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  “ (FilteredPrefix given_data n filtered_2 ) ”
  &&  “ (0 <= (k ÷ 2 )) ”
  &&  “ (k = (2 * (k ÷ 2 ) )) ”
  &&  “ ((n - (k ÷ 2 ) ) = (n - (k ÷ 2 ) )) ”
  &&  “ (0 <= (n - (k ÷ 2 ) )) ”
  &&  “ ((n - (k ÷ 2 ) ) <= n) ”
  &&  “ ((n - (k ÷ 2 ) ) <= (n - (k ÷ 2 ) )) ”
  &&  “ ((n - (k ÷ 2 ) ) <= n) ”
  &&  “ (NoAInterval given_data (n - (k ÷ 2 ) ) (n - (k ÷ 2 ) ) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered_2 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  TT && emp 
|--
  “ (NoAInterval given_data (n - (k ÷ 2 ) ) (n - (k ÷ 2 ) ) ) ”
  &&  “ ((n - (k ÷ 2 ) ) <= n) ”
  &&  “ ((n - (k ÷ 2 ) ) <= n) ”
  &&  “ (0 <= (n - (k ÷ 2 ) )) ”
  &&  “ (k = (2 * (k ÷ 2 ) )) ”
  &&  “ (0 <= (k ÷ 2 )) ”
  &&  “ (FilteredPrefix given_data n filtered ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  (NoAInterval given_data (n - (k ÷ 2 ) ) (n - (k ÷ 2 ) ) )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  ((n - (k ÷ 2 ) ) <= n)
.

Definition solver_entail_wit_4_split_goal_3 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  ((n - (k ÷ 2 ) ) <= n)
.

Definition solver_entail_wit_4_split_goal_4 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  (0 <= (n - (k ÷ 2 ) ))
.

Definition solver_entail_wit_4_split_goal_5 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  (k = (2 * (k ÷ 2 ) ))
.

Definition solver_entail_wit_4_split_goal_6 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  (0 <= (k ÷ 2 ))
.

Definition solver_entail_wit_4_split_goal_7 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) = 0)),
  (FilteredPrefix given_data n filtered )
.

Definition solver_entail_wit_5 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (prefix <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  “ (FilteredPrefix given_data n filtered_2 ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (prefix <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (NoAInterval given_data prefix (i + 1 ) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered_2 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (prefix <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data prefix i )),
  TT && emp 
|--
  “ (NoAInterval given_data (n - suffix ) (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (prefix <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data prefix i )),
  (NoAInterval given_data (n - suffix ) (i + 1 ) )
.

Definition solver_entail_wit_6 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (prefix <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data prefix i )),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  “ (FilteredPrefix given_data n filtered_2 ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (NoAInterval given_data prefix n ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= suffix) ”
  &&  “ (MatchedSuffixPrefix filtered_2 given_data prefix 0 ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered_2 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (prefix <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data prefix i )),
  TT && emp 
|--
  “ (MatchedSuffixPrefix filtered given_data (n - suffix ) 0 ) ”
  &&  “ (NoAInterval given_data (n - suffix ) n ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (prefix <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data prefix i )),
  (MatchedSuffixPrefix filtered given_data (n - suffix ) 0 )
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (prefix <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data prefix i )),
  (NoAInterval given_data (n - suffix ) n )
.

Definition solver_entail_wit_7 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i filtered 0) = (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  “ (FilteredPrefix given_data n filtered_2 ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (NoAInterval given_data prefix n ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= suffix) ”
  &&  “ (MatchedSuffixPrefix filtered_2 given_data prefix (i + 1 ) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered_2 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i filtered 0) = (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  TT && emp 
|--
  “ (MatchedSuffixPrefix filtered given_data (n - suffix ) (i + 1 ) ) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i filtered 0) = (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (MatchedSuffixPrefix filtered given_data (n - suffix ) (i + 1 ) )
.

Definition solver_return_wit_1 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : (i >= suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@replace_Znth Z) (prefix) (0) (((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  EX (result: (@list Z)) ,
  “ (1 = 1) ”
  &&  “ (Spec given_data ((@Some (@list Z)) (result)) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (result)) + 1 ) ((@app Z) (result) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (result)) + 1 ) 100005 )
) \/
(
forall (given_data: (@list Z)) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : (i >= suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@replace_Znth Z) (prefix) (0) (((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  EX (result: (@list Z)) ,
  “ (Spec given_data ((@Some (@list Z)) (result)) ) ”
  &&  (CharArray.full out (((@Zlength Z) (result)) + 1 ) ((@app Z) (result) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (result)) + 1 ) 100005 )
).

Definition solver_return_wit_2 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : ((Znth i filtered 0) <> (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH3 : (i < suffix)) (PreH4 : (n = ((@Zlength Z) (given_data)))) (PreH5 : (1 <= ((@Zlength Z) (given_data)))) (PreH6 : (((@Zlength Z) (given_data)) <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered )) (PreH12 : (0 <= suffix)) (PreH13 : (k = (2 * suffix ))) (PreH14 : (prefix = (n - suffix ))) (PreH15 : (0 <= prefix)) (PreH16 : (prefix <= n)) (PreH17 : (NoAInterval given_data prefix n )) (PreH18 : (0 <= i)) (PreH19 : (i <= suffix)) (PreH20 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (0 = 0) ”
  &&  “ (Spec given_data (@None (@list Z)) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : ((Znth i filtered 0) <> (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH3 : (i < suffix)) (PreH4 : (n = ((@Zlength Z) (given_data)))) (PreH5 : (1 <= ((@Zlength Z) (given_data)))) (PreH6 : (((@Zlength Z) (given_data)) <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered )) (PreH12 : (0 <= suffix)) (PreH13 : (k = (2 * suffix ))) (PreH14 : (prefix = (n - suffix ))) (PreH15 : (0 <= prefix)) (PreH16 : (prefix <= n)) (PreH17 : (NoAInterval given_data prefix n )) (PreH18 : (0 <= i)) (PreH19 : (i <= suffix)) (PreH20 : (MatchedSuffixPrefix filtered given_data prefix i )),
  TT && emp 
|--
  “ (Spec given_data (@None (@list Z)) ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : ((Znth i filtered 0) <> (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH3 : (i < suffix)) (PreH4 : (n = ((@Zlength Z) (given_data)))) (PreH5 : (1 <= ((@Zlength Z) (given_data)))) (PreH6 : (((@Zlength Z) (given_data)) <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered )) (PreH12 : (0 <= suffix)) (PreH13 : (k = (2 * suffix ))) (PreH14 : (prefix = (n - suffix ))) (PreH15 : (0 <= prefix)) (PreH16 : (prefix <= n)) (PreH17 : (NoAInterval given_data prefix n )) (PreH18 : (0 <= i)) (PreH19 : (i <= suffix)) (PreH20 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (Spec given_data (@None (@list Z)) )
.

Definition solver_return_wit_3 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (given_data)))) (PreH5 : (1 <= ((@Zlength Z) (given_data)))) (PreH6 : (((@Zlength Z) (given_data)) <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered )) (PreH12 : (0 <= suffix)) (PreH13 : (k = (2 * suffix ))) (PreH14 : (prefix = (n - suffix ))) (PreH15 : (0 <= prefix)) (PreH16 : (prefix <= n)) (PreH17 : (prefix <= i)) (PreH18 : (i <= n)) (PreH19 : (NoAInterval given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (0 = 0) ”
  &&  “ (Spec given_data (@None (@list Z)) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (given_data)))) (PreH5 : (1 <= ((@Zlength Z) (given_data)))) (PreH6 : (((@Zlength Z) (given_data)) <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered )) (PreH12 : (0 <= suffix)) (PreH13 : (k = (2 * suffix ))) (PreH14 : (prefix = (n - suffix ))) (PreH15 : (0 <= prefix)) (PreH16 : (prefix <= n)) (PreH17 : (prefix <= i)) (PreH18 : (i <= n)) (PreH19 : (NoAInterval given_data prefix i )),
  TT && emp 
|--
  “ (Spec given_data (@None (@list Z)) ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Z) (given_data)))) (PreH5 : (1 <= ((@Zlength Z) (given_data)))) (PreH6 : (((@Zlength Z) (given_data)) <= 100000)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH8 : (0 <= k)) (PreH9 : (k <= n)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data n filtered )) (PreH12 : (0 <= suffix)) (PreH13 : (k = (2 * suffix ))) (PreH14 : (prefix = (n - suffix ))) (PreH15 : (0 <= prefix)) (PreH16 : (prefix <= n)) (PreH17 : (prefix <= i)) (PreH18 : (i <= n)) (PreH19 : (NoAInterval given_data prefix i )),
  (Spec given_data (@None (@list Z)) )
.

Definition solver_return_wit_4 :=
(
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )) (PreH13 : ((Z.land k 1) <> 0)),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
|--
  “ (0 = 0) ”
  &&  “ (Spec given_data (@None (@list Z)) ) ”
  &&  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
) \/
(
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )) (PreH13 : ((Z.land k 1) <> 0)),
  TT && emp 
|--
  “ (Spec given_data (@None (@list Z)) ) ”
  &&  emp
).

Definition solver_return_wit_4_split_goal_1 :=
forall (given_data: (@list Z)) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z) (filtered_2: (@list Z))  (PreH1 : (k = ((@Zlength Z) (filtered_2)))) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )) (PreH13 : ((Z.land k 1) <> 0)),
  (Spec given_data (@None (@list Z)) )
.

Definition solver_partial_solve_wit_1 :=
forall (given_data: (@list Z)) (given: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (given_data)))) (PreH2 : (((@Zlength Z) (given_data)) <= 100000)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH4 : (valid_string given_data )) (PreH5 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH6 : ((string_length (given_data)) < INT_MAX)),
  (store_string given given_data )
  **  (CharArray.undef_full out ((string_length (given_data)) + 1 ) )
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
|--
  “ (valid_string given_data ) ”
  &&  “ ((string_length (given_data)) < INT_MAX) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (valid_string given_data ) ”
  &&  “ ((string_length (given_data)) = ((@Zlength Z) (given_data))) ”
  &&  “ ((string_length (given_data)) < INT_MAX) ”
  &&  (CharArray.undef_full out ((string_length (given_data)) + 1 ) )
  **  (store_string given given_data )
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
.

Definition solver_partial_solve_wit_2 :=
forall (given_data: (@list Z)) (given: Z) (out: Z)  (PreH1 : (1 <= ((@Zlength Z) (given_data)))) (PreH2 : (((@Zlength Z) (given_data)) <= 100000)) (PreH3 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH4 : (valid_string given_data )) (PreH5 : ((string_length (given_data)) = ((@Zlength Z) (given_data)))) (PreH6 : ((string_length (given_data)) < INT_MAX)),
  (store_string out given_data )
  **  (store_string given given_data )
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
|--
  “ (valid_string given_data ) ”
  &&  “ ((string_length (given_data)) < INT_MAX) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (valid_string given_data ) ”
  &&  “ ((string_length (given_data)) = ((@Zlength Z) (given_data))) ”
  &&  “ ((string_length (given_data)) < INT_MAX) ”
  &&  (store_string out given_data )
  **  (CharArray.full given ((string_length (given_data)) + 1 ) (c_string (given_data)) )
  **  (CharArray.undef_seg out ((string_length (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
.

Definition solver_partial_solve_wit_3 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data i filtered ) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i out i 0 (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
.

Definition solver_partial_solve_wit_4 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data i filtered ) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i out i 0 (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
.

Definition solver_partial_solve_wit_5 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (k = ((@Zlength Z) (filtered)))) (PreH12 : (FilteredPrefix given_data i filtered )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) <> 97) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data i filtered ) ”
  &&  (((( &( "stripped" ) ) + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg ( &( "stripped" ) ) (k + 1 ) 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
.

Definition solver_partial_solve_wit_6 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (i: Z) (k: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (k = ((@Zlength Z) (filtered)))) (PreH11 : (FilteredPrefix given_data i filtered )) (PreH12 : ((Z.land k 1) <> 0)),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (i >= n) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= i) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data i filtered ) ”
  &&  “ ((Z.land k 1) <> 0) ”
  &&  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
.

Definition solver_partial_solve_wit_7 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (prefix <= i)) (PreH16 : (i <= n)) (PreH17 : (NoAInterval given_data prefix i )),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data n filtered ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (prefix <= i) ”
  &&  “ (i <= n) ”
  &&  “ (NoAInterval given_data prefix i ) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i out i 0 (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
.

Definition solver_partial_solve_wit_8 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (prefix <= i)) (PreH17 : (i <= n)) (PreH18 : (NoAInterval given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((Znth i ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0) = 97) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data n filtered ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (prefix <= i) ”
  &&  “ (i <= n) ”
  &&  “ (NoAInterval given_data prefix i ) ”
  &&  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
.

Definition solver_partial_solve_wit_9 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i < suffix)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (NoAInterval given_data prefix n )) (PreH16 : (0 <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (i < suffix) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data n filtered ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (NoAInterval given_data prefix n ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= suffix) ”
  &&  “ (MatchedSuffixPrefix filtered given_data prefix i ) ”
  &&  (((( &( "stripped" ) ) + (i * sizeof(CHAR)))) # Char  |-> (Znth i filtered 0))
  **  (CharArray.missing_i ( &( "stripped" ) ) i 0 k filtered )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
.

Definition solver_partial_solve_wit_10 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i < suffix)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (NoAInterval given_data prefix n )) (PreH16 : (0 <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (i < suffix) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data n filtered ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (NoAInterval given_data prefix n ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= suffix) ”
  &&  “ (MatchedSuffixPrefix filtered given_data prefix i ) ”
  &&  (((out + ((prefix + i ) * sizeof(CHAR)))) # Char  |-> (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i out (prefix + i ) 0 (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
.

Definition solver_partial_solve_wit_11 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : ((Znth i filtered 0) <> (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (i < suffix)) (PreH3 : (n = ((@Zlength Z) (given_data)))) (PreH4 : (1 <= ((@Zlength Z) (given_data)))) (PreH5 : (((@Zlength Z) (given_data)) <= 100000)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH7 : (0 <= k)) (PreH8 : (k <= n)) (PreH9 : (k = ((@Zlength Z) (filtered)))) (PreH10 : (FilteredPrefix given_data n filtered )) (PreH11 : (0 <= suffix)) (PreH12 : (k = (2 * suffix ))) (PreH13 : (prefix = (n - suffix ))) (PreH14 : (0 <= prefix)) (PreH15 : (prefix <= n)) (PreH16 : (NoAInterval given_data prefix n )) (PreH17 : (0 <= i)) (PreH18 : (i <= suffix)) (PreH19 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ ((Znth i filtered 0) <> (Znth (prefix + i ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) 0)) ”
  &&  “ (i < suffix) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data n filtered ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (NoAInterval given_data prefix n ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= suffix) ”
  &&  “ (MatchedSuffixPrefix filtered given_data prefix i ) ”
  &&  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
.

Definition solver_partial_solve_wit_12 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i >= suffix)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (NoAInterval given_data prefix n )) (PreH16 : (0 <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (i >= suffix) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data n filtered ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (NoAInterval given_data prefix n ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= suffix) ”
  &&  “ (MatchedSuffixPrefix filtered given_data prefix i ) ”
  &&  (((out + (prefix * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i out prefix 0 (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
.

Definition solver_partial_solve_wit_13 :=
forall (given_data: (@list Z)) (given: Z) (out: Z) (filtered: (@list Z)) (n: Z) (k: Z) (suffix: Z) (prefix: Z) (i: Z)  (PreH1 : (i >= suffix)) (PreH2 : (n = ((@Zlength Z) (given_data)))) (PreH3 : (1 <= ((@Zlength Z) (given_data)))) (PreH4 : (((@Zlength Z) (given_data)) <= 100000)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122)))) (PreH6 : (0 <= k)) (PreH7 : (k <= n)) (PreH8 : (k = ((@Zlength Z) (filtered)))) (PreH9 : (FilteredPrefix given_data n filtered )) (PreH10 : (0 <= suffix)) (PreH11 : (k = (2 * suffix ))) (PreH12 : (prefix = (n - suffix ))) (PreH13 : (0 <= prefix)) (PreH14 : (prefix <= n)) (PreH15 : (NoAInterval given_data prefix n )) (PreH16 : (0 <= i)) (PreH17 : (i <= suffix)) (PreH18 : (MatchedSuffixPrefix filtered given_data prefix i )),
  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@replace_Znth Z) (prefix) (0) (((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
  **  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  “ (i >= suffix) ”
  &&  “ (n = ((@Zlength Z) (given_data))) ”
  &&  “ (1 <= ((@Zlength Z) (given_data))) ”
  &&  “ (((@Zlength Z) (given_data)) <= 100000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (given_data)))) -> ((97 <= (Znth j given_data 0)) /\ ((Znth j given_data 0) <= 122))) ”
  &&  “ (0 <= k) ”
  &&  “ (k <= n) ”
  &&  “ (k = ((@Zlength Z) (filtered))) ”
  &&  “ (FilteredPrefix given_data n filtered ) ”
  &&  “ (0 <= suffix) ”
  &&  “ (k = (2 * suffix )) ”
  &&  “ (prefix = (n - suffix )) ”
  &&  “ (0 <= prefix) ”
  &&  “ (prefix <= n) ”
  &&  “ (NoAInterval given_data prefix n ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= suffix) ”
  &&  “ (MatchedSuffixPrefix filtered given_data prefix i ) ”
  &&  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
  **  (CharArray.full out (((@Zlength Z) (given_data)) + 1 ) ((@replace_Znth Z) (prefix) (0) (((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))))) )
  **  (CharArray.full given (((@Zlength Z) (given_data)) + 1 ) ((@app Z) (given_data) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((@Zlength Z) (given_data)) + 1 ) 100005 )
.

Definition solver_which_implies_wit_1 :=
(
forall (filtered: (@list Z)) (k: Z) ,
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
) \/
(
forall (filtered: (@list Z)) (k: Z) ,
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
).

Definition solver_which_implies_wit_2 :=
(
forall (filtered: (@list Z)) (k: Z) ,
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
) \/
(
forall (filtered: (@list Z)) (k: Z) ,
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
).

Definition solver_which_implies_wit_3 :=
(
forall (filtered: (@list Z)) (k: Z) ,
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
) \/
(
forall (filtered: (@list Z)) (k: Z) ,
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
).

Definition solver_which_implies_wit_4 :=
(
forall (filtered: (@list Z)) (k: Z) ,
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
) \/
(
forall (filtered: (@list Z)) (k: Z) ,
  (CharArray.full ( &( "stripped" ) ) k filtered )
  **  (CharArray.undef_seg ( &( "stripped" ) ) k 100005 )
|--
  EX (filtered_2: (@list Z)) ,
  “ (k = ((@Zlength Z) (filtered_2))) ”
  &&  (CharArray.undef_full ( &( "stripped" ) ) 100005 )
).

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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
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
Axiom proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1.
Axiom proof_of_solver_which_implies_wit_2 : solver_which_implies_wit_2.
Axiom proof_of_solver_which_implies_wit_3 : solver_which_implies_wit_3.
Axiom proof_of_solver_which_implies_wit_4 : solver_which_implies_wit_4.

End VC_Correct.
