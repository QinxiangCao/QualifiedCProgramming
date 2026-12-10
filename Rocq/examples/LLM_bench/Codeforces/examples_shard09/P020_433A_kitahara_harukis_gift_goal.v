From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (weights: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as w), (_ as n)) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i weights 0) = 100) \/ ((Znth i weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  (IntArray.full w n weights )))
  (fun '((_ as w), (_ as n)) retval =>
  (EX (out: Z) ,
  “ (Spec weights out ) ”
  &&  “ (SolverReturnBridge out retval ) ”
  &&  (IntArray.full w n weights )))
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
forall (weights: (@list Z)) (w: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i weights 0) = 100) \/ ((Znth i weights 0) = 200)))) (PreH4 : (n = ((@Zlength Z) (weights)))),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full w n weights )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (weights: (@list Z)) (w: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i weights 0) = 100) \/ ((Znth i weights 0) = 200)))) (PreH4 : (n = ((@Zlength Z) (weights)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full w n weights )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> (total + ((Znth i weights 0) ÷ 100 ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> (total + ((Znth i weights 0) ÷ 100 ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((total + ((Znth i weights 0) ÷ 100 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total + ((Znth i weights 0) ÷ 100 ) )) ”
) \/
(
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((total + ((Znth i weights 0) ÷ 100 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total + ((Znth i weights 0) ÷ 100 ) )) ”
).

Definition solver_safety_wit_5_split_goal_1 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((total + ((Znth i weights 0) ÷ 100 ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_5_split_goal_2 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((INT_MIN) <= (total + ((Znth i weights 0) ÷ 100 ) )) ”
.

Definition solver_safety_wit_6 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ (((Znth i weights 0) <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition solver_safety_wit_7 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition solver_safety_wit_8 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
|--
  “ ((total <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_9 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_10 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : (PrefixUnitTotal weights n total )) (PreH8 : (Spec weights 0 )) (PreH9 : (SolverReturnBridge 0 0 )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )) (PreH9 : (0 <= (205 * sizeof(CHAR)))) (PreH10 : ((205 * sizeof(CHAR)) < INT_MAX)),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
  **  (CharArray.undef_full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )) (PreH9 : (0 <= (205 * sizeof(CHAR)))) (PreH10 : ((205 * sizeof(CHAR)) < INT_MAX)),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
  **  (CharArray.undef_full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 ((@repeat_Z Z) (0) (205)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 ((@repeat_Z Z) (0) (205)) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )) (PreH9 : (ReachTable weights 0 total reach_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (IntArray.full w n weights )
  **  ((( &( "u" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ (((Znth i weights 0) <> (INT_MIN)) \/ (100 <> (-1))) ”
  &&  “ (100 <> 0) ”
.

Definition solver_safety_wit_17 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (IntArray.full w n weights )
  **  ((( &( "u" ) )) # Int  |->_)
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition solver_safety_wit_18 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ ((s - u ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s - u )) ”
.

Definition solver_safety_wit_19 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) <> 0)),
  (CharArray.full ( &( "reach" ) ) 205 reach_l )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full w n weights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_20 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) <> 0)),
  (CharArray.full ( &( "reach" ) ) 205 ((@replace_Znth Z) (s) (1) (reach_l)) )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full w n weights )
|--
  “ ((s - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s - 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) <> 0)),
  (CharArray.full ( &( "reach" ) ) 205 ((@replace_Znth Z) (s) (1) (reach_l)) )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full w n weights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) = 0)),
  (CharArray.full ( &( "reach" ) ) 205 reach_l )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full w n weights )
|--
  “ ((s - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s - 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) = 0)),
  (CharArray.full ( &( "reach" ) ) 205 reach_l )
  **  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full w n weights )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH12 : (1 <= u)) (PreH13 : (u <= 2)) (PreH14 : (ReachTable weights (i + 1 ) total reach_l )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH12 : (1 <= u)) (PreH13 : (u <= 2)) (PreH14 : (ReachTable weights (i + 1 ) total reach_l )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (0 <= (total ÷ 2 ))) (PreH9 : ((total ÷ 2 ) < 205)) (PreH10 : (PrefixUnitTotal weights n total )) (PreH11 : (ReachTable weights n total reach_l )) (PreH12 : (Spec weights (Znth (total ÷ 2 ) reach_l 0) )) (PreH13 : (SolverReturnBridge (Znth (total ÷ 2 ) reach_l 0) (Znth (total ÷ 2 ) reach_l 0) )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ ((total <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_27 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (0 <= (total ÷ 2 ))) (PreH9 : ((total ÷ 2 ) < 205)) (PreH10 : (PrefixUnitTotal weights n total )) (PreH11 : (ReachTable weights n total reach_l )) (PreH12 : (Spec weights (Znth (total ÷ 2 ) reach_l 0) )) (PreH13 : (SolverReturnBridge (Znth (total ÷ 2 ) reach_l 0) (Znth (total ÷ 2 ) reach_l 0) )),
  ((( &( "w" ) )) # Ptr  |-> w)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_entail_wit_1 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i weights 0) = 100) \/ ((Znth i weights 0) = 200)))) (PreH4 : (n = ((@Zlength Z) (weights)))),
  (IntArray.full w n weights )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * 0 )) ”
  &&  “ (PrefixUnitTotal weights 0 0 ) ”
  &&  (IntArray.full w n weights )
) \/
(
forall (weights: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i weights 0) = 100) \/ ((Znth i weights 0) = 200)))) (PreH4 : (n = ((@Zlength Z) (weights)))),
  TT && emp 
|--
  “ (PrefixUnitTotal weights 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (weights: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i weights 0) = 100) \/ ((Znth i weights 0) = 200)))) (PreH4 : (n = ((@Zlength Z) (weights)))),
  (PrefixUnitTotal weights 0 0 )
.

Definition solver_entail_wit_2 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (total + ((Znth i weights 0) ÷ 100 ) )) ”
  &&  “ ((total + ((Znth i weights 0) ÷ 100 ) ) <= (2 * (i + 1 ) )) ”
  &&  “ (PrefixUnitTotal weights (i + 1 ) (total + ((Znth i weights 0) ÷ 100 ) ) ) ”
  &&  (IntArray.full w n weights )
) \/
(
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  TT && emp 
|--
  “ (PrefixUnitTotal weights (i + 1 ) (total + ((Znth i weights 0) ÷ 100 ) ) ) ”
  &&  “ ((total + ((Znth i weights 0) ÷ 100 ) ) <= (2 * (i + 1 ) )) ”
  &&  “ (0 <= (total + ((Znth i weights 0) ÷ 100 ) )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (PrefixUnitTotal weights (i + 1 ) (total + ((Znth i weights 0) ÷ 100 ) ) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  ((total + ((Znth i weights 0) ÷ 100 ) ) <= (2 * (i + 1 ) ))
.

Definition solver_entail_wit_2_split_goal_3 :=
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (0 <= (total + ((Znth i weights 0) ÷ 100 ) ))
.

Definition solver_entail_wit_3 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) <> 0)),
  (IntArray.full w n weights )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (Spec weights 0 ) ”
  &&  “ (SolverReturnBridge 0 0 ) ”
  &&  (IntArray.full w n weights )
) \/
(
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) <> 0)),
  TT && emp 
|--
  “ (SolverReturnBridge 0 0 ) ”
  &&  “ (Spec weights 0 ) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) <> 0)),
  (SolverReturnBridge 0 0 )
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) <> 0)),
  (Spec weights 0 )
.

Definition solver_entail_wit_3_split_goal_3 :=
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) <> 0)),
  (PrefixUnitTotal weights n total )
.

Definition solver_entail_wit_4 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) = 0)),
  (CharArray.undef_full ( &( "reach" ) ) 205 )
  **  (IntArray.full w n weights )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= (205 * sizeof(CHAR))) ”
  &&  “ ((205 * sizeof(CHAR)) < INT_MAX) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.undef_full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) )
) \/
(
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) = 0)),
  (CharArray.undef_full ( &( "reach" ) ) 205 )
|--
  “ (PrefixUnitTotal weights n total ) ”
  &&  (CharArray.undef_full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) )
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) = 0)),
  (CharArray.undef_full ( &( "reach" ) ) 205 )
|--
  “ (PrefixUnitTotal weights n total ) ”
.

Definition solver_entail_wit_4_split_goal_spatial :=
forall (weights: (@list Z)) (n: Z) (i: Z) (total: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )) (PreH11 : ((total % ( 2 ) ) = 0)),
  (CharArray.undef_full ( &( "reach" ) ) 205 )
|--
  (CharArray.undef_full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) )
.

Definition solver_entail_wit_5 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z) (retval: Z)  (PreH1 : (retval = (( &( "reach" ) ) + (0 * sizeof(CHAR))))) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= (205 * sizeof(CHAR)))) (PreH11 : ((205 * sizeof(CHAR)) < INT_MAX)),
  (CharArray.full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((205 * sizeof(CHAR)))) )
  **  (IntArray.full w n weights )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 ((@repeat_Z Z) (0) (205)) )
) \/
(
forall (weights: (@list Z)) (n: Z) (total: Z) (retval: Z)  (PreH1 : (retval = (( &( "reach" ) ) + (0 * sizeof(CHAR))))) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= (205 * sizeof(CHAR)))) (PreH11 : ((205 * sizeof(CHAR)) < INT_MAX)),
  (CharArray.full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((205 * sizeof(CHAR)))) )
|--
  (CharArray.full ( &( "reach" ) ) 205 ((@repeat_Z Z) (0) (205)) )
).

Definition solver_entail_wit_5_split_goal_spatial :=
forall (weights: (@list Z)) (n: Z) (total: Z) (retval: Z)  (PreH1 : (retval = (( &( "reach" ) ) + (0 * sizeof(CHAR))))) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= (205 * sizeof(CHAR)))) (PreH11 : ((205 * sizeof(CHAR)) < INT_MAX)),
  (CharArray.full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) ((@repeat_Z Z) (0) ((205 * sizeof(CHAR)))) )
|--
  (CharArray.full ( &( "reach" ) ) 205 ((@repeat_Z Z) (0) (205)) )
.

Definition solver_entail_wit_6 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )),
  (CharArray.full ( &( "reach" ) ) 205 ((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (205)))) )
  **  (IntArray.full w n weights )
|--
  EX (reach_l: (@list Z)) ,
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (ReachTable weights 0 total reach_l ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
) \/
(
forall (weights: (@list Z)) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )),
  TT && emp 
|--
  “ (ReachTable weights 0 total ((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (205)))) ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )),
  (ReachTable weights 0 total ((@replace_Znth Z) (0) (1) (((@repeat_Z Z) (0) (205)))) )
.

Definition solver_entail_wit_7 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )) (PreH9 : (ReachTable weights 0 total reach_l )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  EX (reach_l_2: (@list Z)) ,
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (ReachTable weights 0 total reach_l_2 ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l_2 )
.

Definition solver_entail_wit_8 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  EX (reach_l_2: (@list Z)) ,
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((Znth i weights 0) ÷ 100 ) = ((Znth i weights 0) ÷ 100 )) ”
  &&  “ (1 <= ((Znth i weights 0) ÷ 100 )) ”
  &&  “ (((Znth i weights 0) ÷ 100 ) <= 2) ”
  &&  “ ((((Znth i weights 0) ÷ 100 ) - 1 ) <= total) ”
  &&  “ (total <= total) ”
  &&  “ (ReachInnerProgress weights i total total reach_l_2 ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l_2 )
) \/
(
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  TT && emp 
|--
  “ (ReachInnerProgress weights i total total reach_l ) ”
  &&  “ ((((Znth i weights 0) ÷ 100 ) - 1 ) <= total) ”
  &&  “ (((Znth i weights 0) ÷ 100 ) <= 2) ”
  &&  “ (1 <= ((Znth i weights 0) ÷ 100 )) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (ReachInnerProgress weights i total total reach_l )
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  ((((Znth i weights 0) ÷ 100 ) - 1 ) <= total)
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (((Znth i weights 0) ÷ 100 ) <= 2)
.

Definition solver_entail_wit_8_split_goal_4 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (1 <= ((Znth i weights 0) ÷ 100 ))
.

Definition solver_entail_wit_9 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s < u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  EX (reach_l_2: (@list Z)) ,
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (u = ((Znth i weights 0) ÷ 100 )) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= 2) ”
  &&  “ (ReachTable weights (i + 1 ) total reach_l_2 ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l_2 )
) \/
(
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s < u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )),
  TT && emp 
|--
  “ (ReachTable weights (i + 1 ) total reach_l ) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s < u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )),
  (ReachTable weights (i + 1 ) total reach_l )
.

Definition solver_entail_wit_10_1 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) <> 0)),
  (CharArray.full ( &( "reach" ) ) 205 ((@replace_Znth Z) (s) (1) (reach_l)) )
  **  (IntArray.full w n weights )
|--
  EX (reach_l_2: (@list Z)) ,
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (u = ((Znth i weights 0) ÷ 100 )) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= 2) ”
  &&  “ ((u - 1 ) <= (s - 1 )) ”
  &&  “ ((s - 1 ) <= total) ”
  &&  “ (ReachInnerProgress weights i (s - 1 ) total reach_l_2 ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l_2 )
) \/
(
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) <> 0)),
  TT && emp 
|--
  “ (ReachInnerProgress weights i (s - 1 ) total ((@replace_Znth Z) (s) (1) (reach_l)) ) ”
  &&  emp
).

Definition solver_entail_wit_10_1_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) <> 0)),
  (ReachInnerProgress weights i (s - 1 ) total ((@replace_Znth Z) (s) (1) (reach_l)) )
.

Definition solver_entail_wit_10_2 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) = 0)),
  (CharArray.full ( &( "reach" ) ) 205 reach_l )
  **  (IntArray.full w n weights )
|--
  EX (reach_l_2: (@list Z)) ,
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (u = ((Znth i weights 0) ÷ 100 )) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= 2) ”
  &&  “ ((u - 1 ) <= (s - 1 )) ”
  &&  “ ((s - 1 ) <= total) ”
  &&  “ (ReachInnerProgress weights i (s - 1 ) total reach_l_2 ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l_2 )
) \/
(
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) = 0)),
  TT && emp 
|--
  “ (ReachInnerProgress weights i (s - 1 ) total reach_l ) ”
  &&  emp
).

Definition solver_entail_wit_10_2_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) = 0)),
  (ReachInnerProgress weights i (s - 1 ) total reach_l )
.

Definition solver_entail_wit_11 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH12 : (1 <= u)) (PreH13 : (u <= 2)) (PreH14 : (ReachTable weights (i + 1 ) total reach_l )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  EX (reach_l_2: (@list Z)) ,
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (ReachTable weights (i + 1 ) total reach_l_2 ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l_2 )
.

Definition solver_entail_wit_12 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  EX (reach_l_2: (@list Z)) ,
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (0 <= (total ÷ 2 )) ”
  &&  “ ((total ÷ 2 ) < 205) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (ReachTable weights n total reach_l_2 ) ”
  &&  “ (Spec weights (Znth (total ÷ 2 ) reach_l_2 0) ) ”
  &&  “ (SolverReturnBridge (Znth (total ÷ 2 ) reach_l_2 0) (Znth (total ÷ 2 ) reach_l_2 0) ) ”
  &&  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l_2 )
) \/
(
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  TT && emp 
|--
  “ (SolverReturnBridge (Znth (total ÷ 2 ) reach_l 0) (Znth (total ÷ 2 ) reach_l 0) ) ”
  &&  “ (Spec weights (Znth (total ÷ 2 ) reach_l 0) ) ”
  &&  “ (ReachTable weights n total reach_l ) ”
  &&  “ ((total ÷ 2 ) < 205) ”
  &&  “ (0 <= (total ÷ 2 )) ”
  &&  emp
).

Definition solver_entail_wit_12_split_goal_1 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (SolverReturnBridge (Znth (total ÷ 2 ) reach_l 0) (Znth (total ÷ 2 ) reach_l 0) )
.

Definition solver_entail_wit_12_split_goal_2 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (Spec weights (Znth (total ÷ 2 ) reach_l 0) )
.

Definition solver_entail_wit_12_split_goal_3 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (ReachTable weights n total reach_l )
.

Definition solver_entail_wit_12_split_goal_4 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  ((total ÷ 2 ) < 205)
.

Definition solver_entail_wit_12_split_goal_5 :=
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (0 <= (total ÷ 2 ))
.

Definition solver_return_wit_1 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (0 <= (total ÷ 2 ))) (PreH9 : ((total ÷ 2 ) < 205)) (PreH10 : (PrefixUnitTotal weights n total )) (PreH11 : (ReachTable weights n total reach_l )) (PreH12 : (Spec weights (Znth (total ÷ 2 ) reach_l 0) )) (PreH13 : (SolverReturnBridge (Znth (total ÷ 2 ) reach_l 0) (Znth (total ÷ 2 ) reach_l 0) )),
  (IntArray.full w n weights )
|--
  EX (out: Z) ,
  “ (Spec weights out ) ”
  &&  “ (SolverReturnBridge out (Znth (total ÷ 2 ) reach_l 0) ) ”
  &&  (IntArray.full w n weights )
) \/
(
forall (weights: (@list Z)) (n: Z) (reach_l: (@list Z)) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (0 <= (total ÷ 2 ))) (PreH9 : ((total ÷ 2 ) < 205)) (PreH10 : (PrefixUnitTotal weights n total )) (PreH11 : (ReachTable weights n total reach_l )) (PreH12 : (Spec weights (Znth (total ÷ 2 ) reach_l 0) )) (PreH13 : (SolverReturnBridge (Znth (total ÷ 2 ) reach_l 0) (Znth (total ÷ 2 ) reach_l 0) )),
  TT && emp 
|--
  EX (out: Z) ,
  “ (Spec weights out ) ”
  &&  “ (SolverReturnBridge out (Znth (total ÷ 2 ) reach_l 0) ) ”
  &&  emp
).

Definition solver_return_wit_2 :=
(
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : (PrefixUnitTotal weights n total )) (PreH8 : (Spec weights 0 )) (PreH9 : (SolverReturnBridge 0 0 )),
  (IntArray.full w n weights )
|--
  EX (out: Z) ,
  “ (Spec weights out ) ”
  &&  “ (SolverReturnBridge out 0 ) ”
  &&  (IntArray.full w n weights )
) \/
(
forall (weights: (@list Z)) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : (PrefixUnitTotal weights n total )) (PreH8 : (Spec weights 0 )) (PreH9 : (SolverReturnBridge 0 0 )),
  TT && emp 
|--
  EX (out: Z) ,
  “ (Spec weights out ) ”
  &&  “ (SolverReturnBridge out 0 ) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (i: Z) (total: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (0 <= total)) (PreH9 : (total <= (2 * i ))) (PreH10 : (PrefixUnitTotal weights i total )),
  (IntArray.full w n weights )
|--
  “ (i < n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (2 * i )) ”
  &&  “ (PrefixUnitTotal weights i total ) ”
  &&  (((w + (i * sizeof(INT)))) # Int  |-> (Znth i weights 0))
  **  (IntArray.missing_i w i 0 n weights )
.

Definition solver_partial_solve_wit_2 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )) (PreH9 : (0 <= (205 * sizeof(CHAR)))) (PreH10 : ((205 * sizeof(CHAR)) < INT_MAX)),
  (IntArray.full w n weights )
  **  (CharArray.undef_full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) )
|--
  “ (0 <= (205 * sizeof(CHAR))) ”
  &&  “ ((205 * sizeof(CHAR)) < INT_MAX) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 127) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= (205 * sizeof(CHAR))) ”
  &&  “ ((205 * sizeof(CHAR)) < INT_MAX) ”
  &&  (CharArray.undef_full (( &( "reach" ) ) + (0 * sizeof(CHAR))) (205 * sizeof(CHAR)) )
  **  (IntArray.full w n weights )
.

Definition solver_partial_solve_wit_3 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (PrefixUnitTotal weights n total )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 ((@repeat_Z Z) (0) (205)) )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  (((( &( "reach" ) ) + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i ( &( "reach" ) ) 0 0 205 ((@repeat_Z Z) (0) (205)) )
  **  (IntArray.full w n weights )
.

Definition solver_partial_solve_wit_4 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ (i < n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (ReachTable weights i total reach_l ) ”
  &&  (((w + (i * sizeof(INT)))) # Int  |-> (Znth i weights 0))
  **  (IntArray.missing_i w i 0 n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
.

Definition solver_partial_solve_wit_5 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ (s >= u) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (u = ((Znth i weights 0) ÷ 100 )) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= 2) ”
  &&  “ ((u - 1 ) <= s) ”
  &&  “ (s <= total) ”
  &&  “ (ReachInnerProgress weights i s total reach_l ) ”
  &&  (((( &( "reach" ) ) + ((s - u ) * sizeof(CHAR)))) # Char  |-> (Znth (s - u ) reach_l 0))
  **  (CharArray.missing_i ( &( "reach" ) ) (s - u ) 0 205 reach_l )
  **  (IntArray.full w n weights )
.

Definition solver_partial_solve_wit_6 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z) (i: Z) (u: Z) (s: Z)  (PreH1 : (s >= u)) (PreH2 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH3 : (n = ((@Zlength Z) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= total)) (PreH7 : (total <= 200)) (PreH8 : ((total % ( 2 ) ) = 0)) (PreH9 : (PrefixUnitTotal weights n total )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (u = ((Znth i weights 0) ÷ 100 ))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1 ) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l )) (PreH18 : ((Znth (s - u ) reach_l 0) <> 0)),
  (CharArray.full ( &( "reach" ) ) 205 reach_l )
  **  (IntArray.full w n weights )
|--
  “ (s >= u) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (u = ((Znth i weights 0) ÷ 100 )) ”
  &&  “ (1 <= u) ”
  &&  “ (u <= 2) ”
  &&  “ ((u - 1 ) <= s) ”
  &&  “ (s <= total) ”
  &&  “ (ReachInnerProgress weights i s total reach_l ) ”
  &&  “ ((Znth (s - u ) reach_l 0) <> 0) ”
  &&  (((( &( "reach" ) ) + (s * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i ( &( "reach" ) ) s 0 205 reach_l )
  **  (IntArray.full w n weights )
.

Definition solver_partial_solve_wit_7 :=
forall (weights: (@list Z)) (w: Z) (n: Z) (reach_l: (@list Z)) (total: Z)  (PreH1 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200)))) (PreH2 : (n = ((@Zlength Z) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= total)) (PreH6 : (total <= 200)) (PreH7 : ((total % ( 2 ) ) = 0)) (PreH8 : (0 <= (total ÷ 2 ))) (PreH9 : ((total ÷ 2 ) < 205)) (PreH10 : (PrefixUnitTotal weights n total )) (PreH11 : (ReachTable weights n total reach_l )) (PreH12 : (Spec weights (Znth (total ÷ 2 ) reach_l 0) )) (PreH13 : (SolverReturnBridge (Znth (total ÷ 2 ) reach_l 0) (Znth (total ÷ 2 ) reach_l 0) )),
  (IntArray.full w n weights )
  **  (CharArray.full ( &( "reach" ) ) 205 reach_l )
|--
  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((Znth j weights 0) = 100) \/ ((Znth j weights 0) = 200))) ”
  &&  “ (n = ((@Zlength Z) (weights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 200) ”
  &&  “ ((total % ( 2 ) ) = 0) ”
  &&  “ (0 <= (total ÷ 2 )) ”
  &&  “ ((total ÷ 2 ) < 205) ”
  &&  “ (PrefixUnitTotal weights n total ) ”
  &&  “ (ReachTable weights n total reach_l ) ”
  &&  “ (Spec weights (Znth (total ÷ 2 ) reach_l 0) ) ”
  &&  “ (SolverReturnBridge (Znth (total ÷ 2 ) reach_l 0) (Znth (total ÷ 2 ) reach_l 0) ) ”
  &&  (((( &( "reach" ) ) + ((total ÷ 2 ) * sizeof(CHAR)))) # Char  |-> (Znth (total ÷ 2 ) reach_l 0))
  **  (CharArray.missing_i ( &( "reach" ) ) (total ÷ 2 ) 0 205 reach_l )
  **  (IntArray.full w n weights )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.

End VC_Correct.
