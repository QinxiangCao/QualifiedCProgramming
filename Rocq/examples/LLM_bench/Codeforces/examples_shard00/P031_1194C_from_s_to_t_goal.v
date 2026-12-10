From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8;  * i8;  * i8], i32)%ctype :=
  fun F =>
ALL (source: (@list Z)),
ALL (target: (@list Z)),
ALL (pool: (@list Z)),
HoareFun ([ * i8;  * i8;  * i8], i32)%ctype
  (fun '((_ as s), ((_ as t), (_ as p))) =>
  (“ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122))) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122))) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122))) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )))
  (fun '((_ as s), ((_ as t), (_ as p))) retval =>
  (“ (Spec source target pool retval ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )))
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
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  ((( &( "j" ) )) # Int  |->_)
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )) (PreH25 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_4 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_5 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_6 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_7 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )) (PreH25 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH26 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_8 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_9 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (source)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Zlength Z) (target)))) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (source)))) (PreH17 : (j < ((@Zlength Z) (target)))) (PreH18 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH19 : (97 <= (Znth j target 0))) (PreH20 : ((Znth j target 0) <= 122)) (PreH21 : (i < ((@Zlength Z) (source)))) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH23 : (97 <= (Znth i source 0))) (PreH24 : ((Znth i source 0) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i )) (PreH26 : (CountState source pool target 0 0 0 counts )) (PreH27 : (NonnegativeCounts counts )) (PreH28 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH29 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (source)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Zlength Z) (target)))) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (source)))) (PreH17 : (j < ((@Zlength Z) (target)))) (PreH18 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH19 : (97 <= (Znth j target 0))) (PreH20 : ((Znth j target 0) <= 122)) (PreH21 : (i < ((@Zlength Z) (source)))) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH23 : (97 <= (Znth i source 0))) (PreH24 : ((Znth i source 0) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i )) (PreH26 : (CountState source pool target 0 0 0 counts )) (PreH27 : (NonnegativeCounts counts )) (PreH28 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH29 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (source)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Zlength Z) (target)))) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (source)))) (PreH17 : (j < ((@Zlength Z) (target)))) (PreH18 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH19 : (97 <= (Znth j target 0))) (PreH20 : ((Znth j target 0) <= 122)) (PreH21 : (i < ((@Zlength Z) (source)))) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH23 : (97 <= (Znth i source 0))) (PreH24 : ((Znth i source 0) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i )) (PreH26 : (CountState source pool target 0 0 0 counts )) (PreH27 : (NonnegativeCounts counts )) (PreH28 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH29 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (source)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Zlength Z) (target)))) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (source)))) (PreH17 : (j < ((@Zlength Z) (target)))) (PreH18 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH19 : (97 <= (Znth j target 0))) (PreH20 : ((Znth j target 0) <= 122)) (PreH21 : (i < ((@Zlength Z) (source)))) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH23 : (97 <= (Znth i source 0))) (PreH24 : ((Znth i source 0) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i )) (PreH26 : (CountState source pool target 0 0 0 counts )) (PreH27 : (NonnegativeCounts counts )) (PreH28 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH29 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (source)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Zlength Z) (target)))) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (source)))) (PreH17 : (j < ((@Zlength Z) (target)))) (PreH18 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH19 : (97 <= (Znth j target 0))) (PreH20 : ((Znth j target 0) <= 122)) (PreH21 : (i < ((@Zlength Z) (source)))) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH23 : (97 <= (Znth i source 0))) (PreH24 : ((Znth i source 0) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i )) (PreH26 : (CountState source pool target 0 0 0 counts )) (PreH27 : (NonnegativeCounts counts )) (PreH28 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH29 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (source)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Zlength Z) (target)))) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (source)))) (PreH17 : (j < ((@Zlength Z) (target)))) (PreH18 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH19 : (97 <= (Znth j target 0))) (PreH20 : ((Znth j target 0) <= 122)) (PreH21 : (i < ((@Zlength Z) (source)))) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH23 : (97 <= (Znth i source 0))) (PreH24 : ((Znth i source 0) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i )) (PreH26 : (CountState source pool target 0 0 0 counts )) (PreH27 : (NonnegativeCounts counts )) (PreH28 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH29 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_18 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_19 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < ((@Zlength Z) (source)))) (PreH3 : (NoSubsequence source target )) (PreH4 : (CountState source pool target 0 0 0 counts )) (PreH5 : (NonnegativeCounts counts )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (i = ((@Zlength Z) (source)))) (PreH11 : (IsSubsequence source target )) (PreH12 : (CountState source pool target 0 0 0 counts )) (PreH13 : (NonnegativeCounts counts )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i < ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH15 : (97 <= (Znth i source 0))) (PreH16 : ((Znth i source 0) <= 122)) (PreH17 : (CountState source pool target i 0 0 counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_22 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i = ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target i 0 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_23 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) ”
.

Definition solver_safety_wit_26 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_27 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) ”
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) ”
).

Definition solver_safety_wit_27_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_27_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i = ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target i 0 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i < ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH15 : (97 <= (Znth i pool 0))) (PreH16 : ((Znth i pool 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_31 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i = ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_32 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_33 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_34 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) ”
.

Definition solver_safety_wit_35 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_36 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) ”
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) ”
).

Definition solver_safety_wit_36_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_36_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i = ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_39 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i < ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH15 : (97 <= (Znth i target 0))) (PreH16 : ((Znth i target 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_40 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i = ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ False ”
.

Definition solver_safety_wit_41 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) ”
.

Definition solver_safety_wit_42 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_43 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) ”
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) ”
).

Definition solver_safety_wit_43_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_43_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ ((INT_MIN) <= ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) ”
.

Definition solver_safety_wit_44 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) ”
.

Definition solver_safety_wit_45 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_46 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_47 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) ”
.

Definition solver_safety_wit_48 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (97 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 97) ”
.

Definition solver_safety_wit_49 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_50 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (IsSubsequence source target )) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (target)))) (PreH4 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) counts )) (PreH5 : (SupplyShortage source pool target )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_51 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) 0) >= 0)) (PreH2 : (97 <= (Znth i target 0))) (PreH3 : ((Znth i target 0) <= 122)) (PreH4 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (target)))) (PreH8 : (((@Zlength Z) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Z) (pool)))) (PreH10 : (((@Zlength Z) (pool)) <= 100)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH14 : (IsSubsequence source target )) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (target)))) (PreH17 : (i < ((@Zlength Z) (target)))) (PreH18 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH19 : (97 <= (Znth i target 0))) (PreH20 : ((Znth i target 0) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_52 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) 0) >= 0)) (PreH2 : (97 <= (Znth i target 0))) (PreH3 : ((Znth i target 0) <= 122)) (PreH4 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (target)))) (PreH8 : (((@Zlength Z) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Z) (pool)))) (PreH10 : (((@Zlength Z) (pool)) <= 100)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH14 : (IsSubsequence source target )) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (target)))) (PreH17 : (i < ((@Zlength Z) (target)))) (PreH18 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH19 : (97 <= (Znth i target 0))) (PreH20 : ((Znth i target 0) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_53 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i = ((@Zlength Z) (target)))) (PreH2 : (IsSubsequence source target )) (PreH3 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) ((@Zlength Z) (target)) counts )) (PreH4 : (NonnegativeCounts counts )) (PreH5 : (CanInsertFromPool source pool target )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "t" ) )) # Ptr  |-> t)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  (IntArray.full ( &( "cnt" ) ) 26 ((@repeat_Z Z) (0) (26)) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  EX (counts: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (source))) ”
  &&  “ (0 < ((@Zlength Z) (target))) ”
  &&  “ ((Znth 0 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 target 0)) ”
  &&  “ (97 <= (Znth 0 target 0)) ”
  &&  “ ((Znth 0 target 0) <= 122) ”
  &&  “ (0 < ((@Zlength Z) (source))) ”
  &&  “ ((Znth 0 ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 source 0)) ”
  &&  “ (97 <= (Znth 0 source 0)) ”
  &&  “ ((Znth 0 source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target 0 0 ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  TT && emp 
|--
  “ (NonnegativeCounts ((@repeat_Z Z) (0) (26)) ) ”
  &&  “ (CountState source pool target 0 0 0 ((@repeat_Z Z) (0) (26)) ) ”
  &&  “ (GreedyPrefixMatch source target 0 0 ) ”
  &&  “ ((Znth 0 ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 source 0)) ”
  &&  “ ((Znth 0 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 target 0)) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  (NonnegativeCounts ((@repeat_Z Z) (0) (26)) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  (CountState source pool target 0 0 0 ((@repeat_Z Z) (0) (26)) )
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  (GreedyPrefixMatch source target 0 0 )
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  ((Znth 0 ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 source 0))
.

Definition solver_entail_wit_1_split_goal_5 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z))  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (source)))) -> ((97 <= (Znth idx source 0)) /\ ((Znth idx source 0) <= 122)))) (PreH8 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (target)))) -> ((97 <= (Znth idx target 0)) /\ ((Znth idx target 0) <= 122)))) (PreH9 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (pool)))) -> ((97 <= (Znth idx pool 0)) /\ ((Znth idx pool 0) <= 122)))),
  ((Znth 0 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 target 0))
.

Definition solver_entail_wit_2_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_2_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_2_3 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )) (PreH25 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_3: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_3 ) ”
  &&  “ (NonnegativeCounts counts_3 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_3 ))
.

Definition solver_entail_wit_2_4 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_3: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_3 ) ”
  &&  “ (NonnegativeCounts counts_3 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_3 ))
.

Definition solver_entail_wit_3_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_3: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_3 ) ”
  &&  “ (NonnegativeCounts counts_3 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_3 ))
.

Definition solver_entail_wit_3_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_3: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_3 ) ”
  &&  “ (NonnegativeCounts counts_3 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_3 ))
.

Definition solver_entail_wit_3_3 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )) (PreH25 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_3_4 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_4_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )) (PreH25 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH26 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_4_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_5_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )) (PreH25 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH26 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_5_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_6 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )) (PreH25 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH26 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_7_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (source)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Zlength Z) (target)))) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (source)))) (PreH17 : (j < ((@Zlength Z) (target)))) (PreH18 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH19 : (97 <= (Znth j target 0))) (PreH20 : ((Znth j target 0) <= 122)) (PreH21 : (i < ((@Zlength Z) (source)))) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH23 : (97 <= (Znth i source 0))) (PreH24 : ((Znth i source 0) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i )) (PreH26 : (CountState source pool target 0 0 0 counts )) (PreH27 : (NonnegativeCounts counts )) (PreH28 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH29 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (source))) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (target))) ”
  &&  “ ((Znth (j + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (source))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 1 ) source 0)) ”
  &&  “ (97 <= (Znth (i + 1 ) source 0)) ”
  &&  “ ((Znth (i + 1 ) source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target (j + 1 ) (i + 1 ) ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (source))) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (target))) ”
  &&  “ ((Znth (j + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (source))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target (j + 1 ) (i + 1 ) ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (source))) ”
  &&  “ ((j + 1 ) < ((@Zlength Z) (target))) ”
  &&  “ ((Znth (j + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (j + 1 ) target 0)) ”
  &&  “ (97 <= (Znth (j + 1 ) target 0)) ”
  &&  “ ((Znth (j + 1 ) target 0) <= 122) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (source))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 1 ) source 0)) ”
  &&  “ (97 <= (Znth (i + 1 ) source 0)) ”
  &&  “ ((Znth (i + 1 ) source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target (j + 1 ) (i + 1 ) ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (source))) ”
  &&  “ ((j + 1 ) < ((@Zlength Z) (target))) ”
  &&  “ ((Znth (j + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (j + 1 ) target 0)) ”
  &&  “ (97 <= (Znth (j + 1 ) target 0)) ”
  &&  “ ((Znth (j + 1 ) target 0) <= 122) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (source))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target (j + 1 ) (i + 1 ) ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
.

Definition solver_entail_wit_7_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (source)))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (0 <= j)) (PreH14 : (j <= ((@Zlength Z) (target)))) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (source)))) (PreH17 : (j < ((@Zlength Z) (target)))) (PreH18 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH19 : (97 <= (Znth j target 0))) (PreH20 : ((Znth j target 0) <= 122)) (PreH21 : (i < ((@Zlength Z) (source)))) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH23 : (97 <= (Znth i source 0))) (PreH24 : ((Znth i source 0) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i )) (PreH26 : (CountState source pool target 0 0 0 counts )) (PreH27 : (NonnegativeCounts counts )) (PreH28 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH29 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (target))) ”
  &&  “ ((Znth (j + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target (j + 1 ) i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ ((j + 1 ) < ((@Zlength Z) (target))) ”
  &&  “ ((Znth (j + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (j + 1 ) target 0)) ”
  &&  “ (97 <= (Znth (j + 1 ) target 0)) ”
  &&  “ ((Znth (j + 1 ) target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target (j + 1 ) i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
.

Definition solver_entail_wit_7_3 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ ((j + 1 ) = ((@Zlength Z) (target))) ”
  &&  “ ((Znth (j + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target (j + 1 ) i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ ((j + 1 ) < ((@Zlength Z) (target))) ”
  &&  “ ((Znth (j + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (j + 1 ) target 0)) ”
  &&  “ (97 <= (Znth (j + 1 ) target 0)) ”
  &&  “ ((Znth (j + 1 ) target 0) <= 122) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target (j + 1 ) i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
.

Definition solver_entail_wit_8_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z))  (j_2: Z) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j_2 = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j_2 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j_2 i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth j_2 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_8_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_9_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_9_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z))  (j_2: Z) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j_2) ”
  &&  “ (j_2 <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j_2 = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j_2 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j_2 i ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth j_2 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_10 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ (NoSubsequence source target ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  TT && emp 
|--
  “ (NoSubsequence source target ) ”
  &&  emp
).

Definition solver_entail_wit_10_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH24 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (NoSubsequence source target )
.

Definition solver_entail_wit_11 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  TT && emp 
|--
  “ (IsSubsequence source target ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (IsSubsequence source target )
.

Definition solver_entail_wit_12 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (i = ((@Zlength Z) (source)))) (PreH11 : (IsSubsequence source target )) (PreH12 : (CountState source pool target 0 0 0 counts )) (PreH13 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (source))) ”
  &&  “ (0 < ((@Zlength Z) (source))) ”
  &&  “ ((Znth 0 ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 source 0)) ”
  &&  “ (97 <= (Znth 0 source 0)) ”
  &&  “ ((Znth 0 source 0) <= 122) ”
  &&  “ (CountState source pool target 0 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (i = ((@Zlength Z) (source)))) (PreH11 : (IsSubsequence source target )) (PreH12 : (CountState source pool target 0 0 0 counts )) (PreH13 : (NonnegativeCounts counts )),
  TT && emp 
|--
  “ ((Znth 0 ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 source 0)) ”
  &&  emp
).

Definition solver_entail_wit_12_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (i = ((@Zlength Z) (source)))) (PreH11 : (IsSubsequence source target )) (PreH12 : (CountState source pool target 0 0 0 counts )) (PreH13 : (NonnegativeCounts counts )),
  ((Znth 0 ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 source 0))
.

Definition solver_entail_wit_13_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i = ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target i 0 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target i 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_13_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i < ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH15 : (97 <= (Znth i source 0))) (PreH16 : ((Znth i source 0) <= 122)) (PreH17 : (CountState source pool target i 0 0 counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target i 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_14_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i = ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target i 0 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (CountState source pool target i 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_14_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i < ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH15 : (97 <= (Znth i source 0))) (PreH16 : ((Znth i source 0) <= 122)) (PreH17 : (CountState source pool target i 0 0 counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (CountState source pool target i 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_15 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i < ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH15 : (97 <= (Znth i source 0))) (PreH16 : ((Znth i source 0) <= 122)) (PreH17 : (CountState source pool target i 0 0 counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (CountState source pool target i 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_16 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (source))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (source))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target (i + 1 ) 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (source))) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (source))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 1 ) source 0)) ”
  &&  “ (97 <= (Znth (i + 1 ) source 0)) ”
  &&  “ ((Znth (i + 1 ) source 0) <= 122) ”
  &&  “ (CountState source pool target (i + 1 ) 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
.

Definition solver_entail_wit_17 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i = ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target i 0 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (pool))) ”
  &&  “ (0 < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth 0 ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 pool 0)) ”
  &&  “ (97 <= (Znth 0 pool 0)) ”
  &&  “ ((Znth 0 pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) 0 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i = ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target i 0 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  TT && emp 
|--
  “ ((Znth 0 ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 pool 0)) ”
  &&  emp
).

Definition solver_entail_wit_17_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i = ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target i 0 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  ((Znth 0 ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 pool 0))
.

Definition solver_entail_wit_18_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i = ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i = ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_18_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i < ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH15 : (97 <= (Znth i pool 0))) (PreH16 : ((Znth i pool 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i = ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_19_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i = ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_19_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i < ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH15 : (97 <= (Znth i pool 0))) (PreH16 : ((Znth i pool 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_20 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i < ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH15 : (97 <= (Znth i pool 0))) (PreH16 : ((Znth i pool 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_21 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) + 1 )) (counts)) )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (pool))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (pool))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) (i + 1 ) 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (pool))) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 1 ) pool 0)) ”
  &&  “ (97 <= (Znth (i + 1 ) pool 0)) ”
  &&  “ ((Znth (i + 1 ) pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) (i + 1 ) 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
.

Definition solver_entail_wit_22 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i = ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (target))) ”
  &&  “ (0 < ((@Zlength Z) (target))) ”
  &&  “ ((Znth 0 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 target 0)) ”
  &&  “ (97 <= (Znth 0 target 0)) ”
  &&  “ ((Znth 0 target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) 0 counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i = ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  TT && emp 
|--
  “ ((Znth 0 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 target 0)) ”
  &&  emp
).

Definition solver_entail_wit_22_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i = ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  ((Znth 0 ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth 0 target 0))
.

Definition solver_entail_wit_23_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i = ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i = ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_23_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i < ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH15 : (97 <= (Znth i target 0))) (PreH16 : ((Znth i target 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i = ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_24_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i = ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
.

Definition solver_entail_wit_24_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i < ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH15 : (97 <= (Znth i target 0))) (PreH16 : ((Znth i target 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_25 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i < ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH15 : (97 <= (Znth i target 0))) (PreH16 : ((Znth i target 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH18 : (NonnegativeCounts counts )) (PreH19 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_entail_wit_26 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) 0) < 0)) (PreH2 : (97 <= (Znth i target 0))) (PreH3 : ((Znth i target 0) <= 122)) (PreH4 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (target)))) (PreH8 : (((@Zlength Z) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Z) (pool)))) (PreH10 : (((@Zlength Z) (pool)) <= 100)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH14 : (IsSubsequence source target )) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (target)))) (PreH17 : (i < ((@Zlength Z) (target)))) (PreH18 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH19 : (97 <= (Znth i target 0))) (PreH20 : ((Znth i target 0) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  EX (counts_2: (@list Z)) ,
  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) counts_2 ) ”
  &&  “ (SupplyShortage source pool target ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) 0) < 0)) (PreH2 : (97 <= (Znth i target 0))) (PreH3 : ((Znth i target 0) <= 122)) (PreH4 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (target)))) (PreH8 : (((@Zlength Z) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Z) (pool)))) (PreH10 : (((@Zlength Z) (pool)) <= 100)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH14 : (IsSubsequence source target )) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (target)))) (PreH17 : (i < ((@Zlength Z) (target)))) (PreH18 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH19 : (97 <= (Znth i target 0))) (PreH20 : ((Znth i target 0) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  TT && emp 
|--
  “ (SupplyShortage source pool target ) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) ) ”
  &&  emp
).

Definition solver_entail_wit_26_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) 0) < 0)) (PreH2 : (97 <= (Znth i target 0))) (PreH3 : ((Znth i target 0) <= 122)) (PreH4 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (target)))) (PreH8 : (((@Zlength Z) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Z) (pool)))) (PreH10 : (((@Zlength Z) (pool)) <= 100)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH14 : (IsSubsequence source target )) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (target)))) (PreH17 : (i < ((@Zlength Z) (target)))) (PreH18 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH19 : (97 <= (Znth i target 0))) (PreH20 : ((Znth i target 0) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (SupplyShortage source pool target )
.

Definition solver_entail_wit_26_split_goal_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) 0) < 0)) (PreH2 : (97 <= (Znth i target 0))) (PreH3 : ((Znth i target 0) <= 122)) (PreH4 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (target)))) (PreH8 : (((@Zlength Z) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Z) (pool)))) (PreH10 : (((@Zlength Z) (pool)) <= 100)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH14 : (IsSubsequence source target )) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (target)))) (PreH17 : (i < ((@Zlength Z) (target)))) (PreH18 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH19 : (97 <= (Znth i target 0))) (PreH20 : ((Znth i target 0) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
.

Definition solver_entail_wit_27 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : ((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) 0) >= 0)) (PreH2 : (97 <= (Znth i target 0))) (PreH3 : ((Znth i target 0) <= 122)) (PreH4 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH5 : (1 <= ((@Zlength Z) (source)))) (PreH6 : (((@Zlength Z) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (target)))) (PreH8 : (((@Zlength Z) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Z) (pool)))) (PreH10 : (((@Zlength Z) (pool)) <= 100)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH14 : (IsSubsequence source target )) (PreH15 : (0 <= i)) (PreH16 : (i <= ((@Zlength Z) (target)))) (PreH17 : (i < ((@Zlength Z) (target)))) (PreH18 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH19 : (97 <= (Znth i target 0))) (PreH20 : ((Znth i target 0) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ ((i + 1 ) = ((@Zlength Z) (target))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
  ||
  (EX (counts_2: (@list Z)) ,
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (target))) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (target))) ”
  &&  “ ((Znth (i + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth (i + 1 ) target 0)) ”
  &&  “ (97 <= (Znth (i + 1 ) target 0)) ”
  &&  “ ((Znth (i + 1 ) target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 ))
.

Definition solver_entail_wit_28 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i = ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  EX (counts_2: (@list Z)) ,
  “ (i = ((@Zlength Z) (target))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) ((@Zlength Z) (target)) counts_2 ) ”
  &&  “ (NonnegativeCounts counts_2 ) ”
  &&  “ (CanInsertFromPool source pool target ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts_2 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i = ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  TT && emp 
|--
  “ (CanInsertFromPool source pool target ) ”
  &&  emp
).

Definition solver_entail_wit_28_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i = ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH16 : (NonnegativeCounts counts )) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CanInsertFromPool source pool target )
.

Definition solver_return_wit_1 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (i = ((@Zlength Z) (target)))) (PreH2 : (IsSubsequence source target )) (PreH3 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) ((@Zlength Z) (target)) counts )) (PreH4 : (NonnegativeCounts counts )) (PreH5 : (CanInsertFromPool source pool target )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (Spec source target pool 1 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i = ((@Zlength Z) (target)))) (PreH2 : (IsSubsequence source target )) (PreH3 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) ((@Zlength Z) (target)) counts )) (PreH4 : (NonnegativeCounts counts )) (PreH5 : (CanInsertFromPool source pool target )),
  TT && emp 
|--
  “ (Spec source target pool 1 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (i = ((@Zlength Z) (target)))) (PreH2 : (IsSubsequence source target )) (PreH3 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) ((@Zlength Z) (target)) counts )) (PreH4 : (NonnegativeCounts counts )) (PreH5 : (CanInsertFromPool source pool target )),
  (Spec source target pool 1 )
.

Definition solver_return_wit_2 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (IsSubsequence source target )) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (target)))) (PreH4 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) counts )) (PreH5 : (SupplyShortage source pool target )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (Spec source target pool 0 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (IsSubsequence source target )) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (target)))) (PreH4 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) counts )) (PreH5 : (SupplyShortage source pool target )),
  TT && emp 
|--
  “ (Spec source target pool 0 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (IsSubsequence source target )) (PreH2 : (0 <= i)) (PreH3 : (i < ((@Zlength Z) (target)))) (PreH4 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) (i + 1 ) counts )) (PreH5 : (SupplyShortage source pool target )),
  (Spec source target pool 0 )
.

Definition solver_return_wit_3 :=
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < ((@Zlength Z) (source)))) (PreH3 : (NoSubsequence source target )) (PreH4 : (CountState source pool target 0 0 0 counts )) (PreH5 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (Spec source target pool 0 ) ”
  &&  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
) \/
(
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < ((@Zlength Z) (source)))) (PreH3 : (NoSubsequence source target )) (PreH4 : (CountState source pool target 0 0 0 counts )) (PreH5 : (NonnegativeCounts counts )),
  TT && emp 
|--
  “ (Spec source target pool 0 ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (counts: (@list Z)) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < ((@Zlength Z) (source)))) (PreH3 : (NoSubsequence source target )) (PreH4 : (CountState source pool target 0 0 0 counts )) (PreH5 : (NonnegativeCounts counts )),
  (Spec source target pool 0 )
.

Definition solver_partial_solve_wit_1 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t j 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_2 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t j 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_3 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t j 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_4 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t j 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_5 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i < ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH20 : (97 <= (Znth i source 0))) (PreH21 : ((Znth i source 0) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i )) (PreH23 : (CountState source pool target 0 0 0 counts )) (PreH24 : (NonnegativeCounts counts )) (PreH25 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_6 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j < ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH16 : (97 <= (Znth j target 0))) (PreH17 : ((Znth j target 0) <= 122)) (PreH18 : (i = ((@Zlength Z) (source)))) (PreH19 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_7 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < ((@Zlength Z) (source)))) (PreH3 : (1 <= ((@Zlength Z) (source)))) (PreH4 : (((@Zlength Z) (source)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (target)))) (PreH6 : (((@Zlength Z) (target)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (pool)))) (PreH8 : (((@Zlength Z) (pool)) <= 100)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH12 : (0 <= j)) (PreH13 : (j <= ((@Zlength Z) (target)))) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (j < ((@Zlength Z) (target)))) (PreH17 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH18 : (97 <= (Znth j target 0))) (PreH19 : ((Znth j target 0) <= 122)) (PreH20 : (i < ((@Zlength Z) (source)))) (PreH21 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH22 : (97 <= (Znth i source 0))) (PreH23 : ((Znth i source 0) <= 122)) (PreH24 : (GreedyPrefixMatch source target j i )) (PreH25 : (CountState source pool target 0 0 0 counts )) (PreH26 : (NonnegativeCounts counts )) (PreH27 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH28 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_8 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < ((@Zlength Z) (source)))) (PreH3 : (1 <= ((@Zlength Z) (source)))) (PreH4 : (((@Zlength Z) (source)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (target)))) (PreH6 : (((@Zlength Z) (target)) <= 100)) (PreH7 : (1 <= ((@Zlength Z) (pool)))) (PreH8 : (((@Zlength Z) (pool)) <= 100)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH12 : (0 <= j)) (PreH13 : (j <= ((@Zlength Z) (target)))) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (j < ((@Zlength Z) (target)))) (PreH17 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0))) (PreH18 : (97 <= (Znth j target 0))) (PreH19 : ((Znth j target 0) <= 122)) (PreH20 : (i < ((@Zlength Z) (source)))) (PreH21 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH22 : (97 <= (Znth i source 0))) (PreH23 : ((Znth i source 0) <= 122)) (PreH24 : (GreedyPrefixMatch source target j i )) (PreH25 : (CountState source pool target 0 0 0 counts )) (PreH26 : (NonnegativeCounts counts )) (PreH27 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)) (PreH28 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (0 <= i) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j < ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth j target 0)) ”
  &&  “ (97 <= (Znth j target 0)) ”
  &&  “ ((Znth j target 0) <= 122) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char  |-> (Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t j 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_9 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i )) (PreH21 : (CountState source pool target 0 0 0 counts )) (PreH22 : (NonnegativeCounts counts )) (PreH23 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_10 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (j: Z) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (0 <= j)) (PreH11 : (j <= ((@Zlength Z) (target)))) (PreH12 : (0 <= i)) (PreH13 : (i <= ((@Zlength Z) (source)))) (PreH14 : (j = ((@Zlength Z) (target)))) (PreH15 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH16 : (i = ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH18 : (GreedyPrefixMatch source target j i )) (PreH19 : (CountState source pool target 0 0 0 counts )) (PreH20 : (NonnegativeCounts counts )) (PreH21 : ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= ((@Zlength Z) (target))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (j = ((@Zlength Z) (target))) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (GreedyPrefixMatch source target j i ) ”
  &&  “ (CountState source pool target 0 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth j ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_11 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i = ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target i 0 0 counts )) (PreH16 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i = ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target i 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_12 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (source)))) (PreH13 : (i < ((@Zlength Z) (source)))) (PreH14 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH15 : (97 <= (Znth i source 0))) (PreH16 : ((Znth i source 0) <= 122)) (PreH17 : (CountState source pool target i 0 0 counts )) (PreH18 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (CountState source pool target i 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_13 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (CountState source pool target i 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_14 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (CountState source pool target i 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "cnt" ) ) + (((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) 0 26 counts )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
.

Definition solver_partial_solve_wit_15 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i source 0))) (PreH2 : ((Znth i source 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (source)))) (PreH16 : (i < ((@Zlength Z) (source)))) (PreH17 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0))) (PreH18 : (97 <= (Znth i source 0))) (PreH19 : ((Znth i source 0) <= 122)) (PreH20 : (CountState source pool target i 0 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (source))) ”
  &&  “ (i < ((@Zlength Z) (source))) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i source 0)) ”
  &&  “ (97 <= (Znth i source 0)) ”
  &&  “ ((Znth i source 0) <= 122) ”
  &&  “ (CountState source pool target i 0 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "cnt" ) ) + (((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) 0 26 counts )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
.

Definition solver_partial_solve_wit_16 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i = ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH16 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i = ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((p + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i p i 0 (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_17 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (pool)))) (PreH13 : (i < ((@Zlength Z) (pool)))) (PreH14 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH15 : (97 <= (Znth i pool 0))) (PreH16 : ((Znth i pool 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH18 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((p + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i p i 0 (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_18 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((p + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i p i 0 (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_19 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "cnt" ) ) + (((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) 0 26 counts )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
.

Definition solver_partial_solve_wit_20 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i pool 0))) (PreH2 : ((Znth i pool 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (pool)))) (PreH16 : (i < ((@Zlength Z) (pool)))) (PreH17 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0))) (PreH18 : (97 <= (Znth i pool 0))) (PreH19 : ((Znth i pool 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) i 0 counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (pool))) ”
  &&  “ (i < ((@Zlength Z) (pool))) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i pool 0)) ”
  &&  “ (97 <= (Znth i pool 0)) ”
  &&  “ ((Znth i pool 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) i 0 counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "cnt" ) ) + (((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) 0 26 counts )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
.

Definition solver_partial_solve_wit_21 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i = ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0)) (PreH15 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH16 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i = ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = 0) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t i 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_22 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (1 <= ((@Zlength Z) (source)))) (PreH2 : (((@Zlength Z) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Z) (target)))) (PreH4 : (((@Zlength Z) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Z) (pool)))) (PreH6 : (((@Zlength Z) (pool)) <= 100)) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH10 : (IsSubsequence source target )) (PreH11 : (0 <= i)) (PreH12 : (i <= ((@Zlength Z) (target)))) (PreH13 : (i < ((@Zlength Z) (target)))) (PreH14 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH15 : (97 <= (Znth i target 0))) (PreH16 : ((Znth i target 0) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH18 : (NonnegativeCounts counts )),
  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t i 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_23 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t i 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_24 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t i 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
.

Definition solver_partial_solve_wit_25 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
  **  (IntArray.full ( &( "cnt" ) ) 26 counts )
|--
  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "cnt" ) ) + (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) 0 26 counts )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
.

Definition solver_partial_solve_wit_26 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 counts )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "cnt" ) ) + (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) 0 26 counts )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
.

Definition solver_partial_solve_wit_27 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i t i 0 (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
.

Definition solver_partial_solve_wit_28 :=
forall (source: (@list Z)) (target: (@list Z)) (pool: (@list Z)) (s: Z) (t: Z) (p: Z) (counts: (@list Z)) (i: Z)  (PreH1 : (97 <= (Znth i target 0))) (PreH2 : ((Znth i target 0) <= 122)) (PreH3 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH4 : (1 <= ((@Zlength Z) (source)))) (PreH5 : (((@Zlength Z) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Z) (target)))) (PreH7 : (((@Zlength Z) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Z) (pool)))) (PreH9 : (((@Zlength Z) (pool)) <= 100)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122)))) (PreH13 : (IsSubsequence source target )) (PreH14 : (0 <= i)) (PreH15 : (i <= ((@Zlength Z) (target)))) (PreH16 : (i < ((@Zlength Z) (target)))) (PreH17 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0))) (PreH18 : (97 <= (Znth i target 0))) (PreH19 : ((Znth i target 0) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts )) (PreH21 : (NonnegativeCounts counts )) (PreH22 : ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0)),
  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
|--
  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (1 <= ((@Zlength Z) (source))) ”
  &&  “ (((@Zlength Z) (source)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (target))) ”
  &&  “ (((@Zlength Z) (target)) <= 100) ”
  &&  “ (1 <= ((@Zlength Z) (pool))) ”
  &&  “ (((@Zlength Z) (pool)) <= 100) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (source)))) -> ((97 <= (Znth k source 0)) /\ ((Znth k source 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (target)))) -> ((97 <= (Znth k target 0)) /\ ((Znth k target 0) <= 122))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < ((@Zlength Z) (pool)))) -> ((97 <= (Znth k pool 0)) /\ ((Znth k pool 0) <= 122))) ”
  &&  “ (IsSubsequence source target ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= ((@Zlength Z) (target))) ”
  &&  “ (i < ((@Zlength Z) (target))) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) = (Znth i target 0)) ”
  &&  “ (97 <= (Znth i target 0)) ”
  &&  “ ((Znth i target 0) <= 122) ”
  &&  “ (CountState source pool target ((@Zlength Z) (source)) ((@Zlength Z) (pool)) i counts ) ”
  &&  “ (NonnegativeCounts counts ) ”
  &&  “ ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) <> 0) ”
  &&  (((( &( "cnt" ) ) + (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) * sizeof(INT)))) # Int  |-> (Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) 0))
  **  (IntArray.missing_i ( &( "cnt" ) ) ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) 0 26 ((@replace_Znth Z) (((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 )) (((Znth ((Znth i ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) 0) - 97 ) counts 0) - 1 )) (counts)) )
  **  (CharArray.full t (((@Zlength Z) (target)) + 1 ) ((@app Z) (target) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.full s (((@Zlength Z) (source)) + 1 ) ((@app Z) (source) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (((@Zlength Z) (source)) + 1 ) 105 )
  **  (CharArray.undef_seg t (((@Zlength Z) (target)) + 1 ) 105 )
  **  (CharArray.full p (((@Zlength Z) (pool)) + 1 ) ((@app Z) (pool) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg p (((@Zlength Z) (pool)) + 1 ) 105 )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3.
Axiom proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Axiom proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Axiom proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1.
Axiom proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2.
Axiom proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Axiom proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Axiom proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Axiom proof_of_solver_entail_wit_16 : solver_entail_wit_16.
Axiom proof_of_solver_entail_wit_17 : solver_entail_wit_17.
Axiom proof_of_solver_entail_wit_18_1 : solver_entail_wit_18_1.
Axiom proof_of_solver_entail_wit_18_2 : solver_entail_wit_18_2.
Axiom proof_of_solver_entail_wit_19_1 : solver_entail_wit_19_1.
Axiom proof_of_solver_entail_wit_19_2 : solver_entail_wit_19_2.
Axiom proof_of_solver_entail_wit_20 : solver_entail_wit_20.
Axiom proof_of_solver_entail_wit_21 : solver_entail_wit_21.
Axiom proof_of_solver_entail_wit_22 : solver_entail_wit_22.
Axiom proof_of_solver_entail_wit_23_1 : solver_entail_wit_23_1.
Axiom proof_of_solver_entail_wit_23_2 : solver_entail_wit_23_2.
Axiom proof_of_solver_entail_wit_24_1 : solver_entail_wit_24_1.
Axiom proof_of_solver_entail_wit_24_2 : solver_entail_wit_24_2.
Axiom proof_of_solver_entail_wit_25 : solver_entail_wit_25.
Axiom proof_of_solver_entail_wit_26 : solver_entail_wit_26.
Axiom proof_of_solver_entail_wit_27 : solver_entail_wit_27.
Axiom proof_of_solver_entail_wit_28 : solver_entail_wit_28.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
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

End VC_Correct.
