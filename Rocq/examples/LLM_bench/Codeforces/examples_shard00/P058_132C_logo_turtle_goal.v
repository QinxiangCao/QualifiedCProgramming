From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P058_132C_logo_turtle_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8; i32], i32)%ctype :=
  fun F =>
ALL (n: Z),
ALL (commands: (@list Z)),
HoareFun ([ * i8; i32], i32)%ctype
  (fun '((_ as s), (_ as changes)) =>
  (“ (1 <= ((@Zlength Z) (commands))) ”
  &&  “ (((@Zlength Z) (commands)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84))) ”
  &&  “ (changes = n) ”
  &&  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )))
  (fun '((_ as s), (_ as changes)) retval =>
  (“ (Spec n commands retval ) ”
  &&  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )))
  F.
End solver.
Module free.
Definition free_uchar : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (cells: Z)  (values: (@list Z)) ,
  (UCharArray.full ptr cells values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module abs.
Definition abs_logo_position : naive_C_Rules.Spec ([i32], i32)%ctype :=
  fun F =>
HoareFun ([i32], i32)%ctype
  (fun value =>
  (“ (INT_MIN < value) ”
  &&  “ (value <= INT_MAX) ”
  &&  emp))
  (fun value retval =>
(orp
  (“ (0 <= value) ”
  &&  “ (retval = value) ”
  &&  emp)
  (“ (value < 0) ”
  &&  “ (retval = (-value)) ”
  &&  emp)))
  F.
End abs.
Module calloc.
Definition calloc_uchar : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cells: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cells) ”
  &&  “ (cells <= INT_MAX) ”
  &&  “ (nmemb = cells) ”
  &&  “ (size = 1) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (UCharArray.full retval cells ((@repeat_Z Z) (0) (cells)) )))
  F.
End calloc.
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
Definition memset_uchar_zero : naive_C_Rules.Spec ([ * i8; i32; i32],  * i8)%ctype :=
  fun F =>
ALL (old: (@list Z)),
HoareFun ([ * i8; i32; i32],  * i8)%ctype
  (fun '((_ as s), ((_ as c), (_ as n))) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (c = 0) ”
  &&  “ (((@Zlength Z) (old)) = n) ”
  &&  (UCharArray.full s n old )))
  (fun '((_ as s), ((_ as c), (_ as n))) retval =>
  (“ (retval = s) ”
  &&  (UCharArray.full s n ((@repeat_Z Z) (0) (n)) )))
  F.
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
Definition strlen_logo_commands : naive_C_Rules.Spec ([ * i8], i32)%ctype :=
  fun F =>
ALL (text: (@list Z)),
HoareFun ([ * i8], i32)%ctype
  (fun s =>
  (“ (0 <= ((@Zlength Z) (text))) ”
  &&  “ (((@Zlength Z) (text)) < INT_MAX) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (text)))) -> (((Znth i text 0) = 70) \/ ((Znth i text 0) = 84))) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )))
  (fun s retval =>
  (“ (retval = ((@Zlength Z) (text))) ”
  &&  (CharArray.full s (((@Zlength Z) (text)) + 1 ) ((@app Z) (text) (((@cons Z) (0) ((@nil Z))))) )))
  F.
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
Definition free_uchar : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_uchar.
End free.
Module abs.
Definition abs_logo_position : Assertion :=
  func_ptr_spec ( &( "abs" ) ) Specs.abs.abs_logo_position.
End abs.
Module calloc.
Definition calloc_uchar : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_uchar.
End calloc.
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
Definition memset_uchar_zero : Assertion :=
  func_ptr_spec ( &( "memset" ) ) Specs.memset.memset_uchar_zero.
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
Definition strlen_logo_commands : Assertion :=
  func_ptr_spec ( &( "strlen" ) ) Specs.strlen.strlen_logo_commands.
Definition default : Assertion :=
  func_ptr_spec ( &( "strlen" ) ) Specs.strlen.default.
End strlen.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  ((( &( "W" ) )) # Int  |->_)
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (((2 * retval ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * retval ) + 1 )) ”
.

Definition solver_safety_wit_2 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  ((( &( "W" ) )) # Int  |->_)
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ ((2 * retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * retval )) ”
.

Definition solver_safety_wit_3 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  ((( &( "W" ) )) # Int  |->_)
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_4 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  ((( &( "W" ) )) # Int  |->_)
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ ((changes + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (changes + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_8 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  ((( &( "dp" ) )) # Ptr  |->_)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = ((@Zlength Z) (commands)))) (PreH3 : (1 <= ((@Zlength Z) (commands)))) (PreH4 : (((@Zlength Z) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH8 : (changes = n)),
  ((( &( "ndp" ) )) # Ptr  |->_)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ ((changes + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (changes + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = ((@Zlength Z) (commands)))) (PreH3 : (1 <= ((@Zlength Z) (commands)))) (PreH4 : (((@Zlength Z) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH8 : (changes = n)),
  ((( &( "ndp" ) )) # Ptr  |->_)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = ((@Zlength Z) (commands)))) (PreH3 : (1 <= ((@Zlength Z) (commands)))) (PreH4 : (((@Zlength Z) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH8 : (changes = n)),
  ((( &( "ndp" ) )) # Ptr  |->_)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_12 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = ((@Zlength Z) (commands)))) (PreH3 : (1 <= ((@Zlength Z) (commands)))) (PreH4 : (((@Zlength Z) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH8 : (changes = n)),
  ((( &( "ndp" ) )) # Ptr  |->_)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval )) ”
.

Definition solver_safety_wit_14 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ ((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) )) ”
.

Definition solver_safety_wit_15 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (((0 * 2 ) + 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((0 * 2 ) + 0 )) ”
.

Definition solver_safety_wit_16 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ ((0 * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 * 2 )) ”
.

Definition solver_safety_wit_17 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_19 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_21 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@replace_Znth Z) (((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval )) (1) (((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))))) )
  **  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  ((( &( "ndp" ) )) # Ptr  |-> retval_3)
  **  ((( &( "dp" ) )) # Ptr  |-> retval_2)
  **  ((( &( "O" ) )) # Int  |-> retval)
  **  ((( &( "W" ) )) # Int  |-> ((2 * retval ) + 1 ))
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_22 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((changes + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (changes + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_24 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_26 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  ((( &( "c" ) )) # Int  |->_)
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * W ))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_27 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dp: Z) (ndp: Z)  (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= (changes + 1 ))) (PreH15 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH16 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands i changes current_table )) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c ) * W ) next_table )),
  ((( &( "dir" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_28 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= i)) (PreH11 : (i < len)) (PreH12 : (0 <= c)) (PreH13 : (c <= changes)) (PreH14 : (0 <= dir)) (PreH15 : (dir <= 2)) (PreH16 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands i changes current_table )) (PreH22 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_29 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((((c * 2 ) + dir ) * W ) + pos ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((c * 2 ) + dir ) * W ) + pos )) ”
.

Definition solver_safety_wit_31 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((c * 2 ) + dir ) * W ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c * 2 ) + dir ) * W )) ”
.

Definition solver_safety_wit_32 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((c * 2 ) + dir ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c * 2 ) + dir )) ”
.

Definition solver_safety_wit_33 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c * 2 )) ”
.

Definition solver_safety_wit_34 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_35 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)),
  ((( &( "flip" ) )) # Int  |->_)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_36 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= i)) (PreH11 : (i < len)) (PreH12 : (0 <= c)) (PreH13 : (c <= changes)) (PreH14 : (0 <= dir)) (PreH15 : (dir < 2)) (PreH16 : (0 <= pos)) (PreH17 : (pos < W)) (PreH18 : (0 <= flip)) (PreH19 : (flip <= 2)) (PreH20 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH21 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands i changes current_table )) (PreH27 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip <= 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos < W)) (PreH19 : (0 <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH22 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH23 : (dp <> 0)) (PreH24 : (ndp <> 0)) (PreH25 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (TurtleLayerMeaning commands i changes current_table )) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + flip ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + flip )) ”
.

Definition solver_safety_wit_38 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((c + flip ) <= changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= i)) (PreH13 : (i < len)) (PreH14 : (0 <= c)) (PreH15 : (c <= changes)) (PreH16 : (0 <= dir)) (PreH17 : (dir < 2)) (PreH18 : (0 <= pos)) (PreH19 : (pos < W)) (PreH20 : (0 <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH23 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH24 : (dp <> 0)) (PreH25 : (ndp <> 0)) (PreH26 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (TurtleLayerMeaning commands i changes current_table )) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH30 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (84 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 84) ”
.

Definition solver_safety_wit_39 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH2 : ((c + flip ) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Z) (commands)))) (PreH6 : (W = ((2 * len ) + 1 ))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH13 : (0 <= i)) (PreH14 : (i < len)) (PreH15 : (0 <= c)) (PreH16 : (c <= changes)) (PreH17 : (0 <= dir)) (PreH18 : (dir < 2)) (PreH19 : (0 <= pos)) (PreH20 : (pos < W)) (PreH21 : (0 <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH24 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH25 : (dp <> 0)) (PreH26 : (ndp <> 0)) (PreH27 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (TurtleLayerMeaning commands i changes current_table )) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH31 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (70 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 70) ”
.

Definition solver_safety_wit_40 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH2 : ((c + flip ) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Z) (commands)))) (PreH6 : (W = ((2 * len ) + 1 ))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH13 : (0 <= i)) (PreH14 : (i < len)) (PreH15 : (0 <= c)) (PreH16 : (c <= changes)) (PreH17 : (0 <= dir)) (PreH18 : (dir < 2)) (PreH19 : (0 <= pos)) (PreH20 : (pos < W)) (PreH21 : (0 <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH24 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH25 : (dp <> 0)) (PreH26 : (ndp <> 0)) (PreH27 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (TurtleLayerMeaning commands i changes current_table )) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH31 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (84 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 84) ”
.

Definition solver_safety_wit_41 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH2 : ((c + flip ) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Z) (commands)))) (PreH6 : (W = ((2 * len ) + 1 ))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH13 : (0 <= i)) (PreH14 : (i < len)) (PreH15 : (0 <= c)) (PreH16 : (c <= changes)) (PreH17 : (0 <= dir)) (PreH18 : (dir < 2)) (PreH19 : (0 <= pos)) (PreH20 : (pos < W)) (PreH21 : (0 <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH24 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH25 : (dp <> 0)) (PreH26 : (ndp <> 0)) (PreH27 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (TurtleLayerMeaning commands i changes current_table )) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH31 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (84 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 84) ”
.

Definition solver_safety_wit_42 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH2 : ((c + flip ) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Z) (commands)))) (PreH6 : (W = ((2 * len ) + 1 ))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH13 : (0 <= i)) (PreH14 : (i < len)) (PreH15 : (0 <= c)) (PreH16 : (c <= changes)) (PreH17 : (0 <= dir)) (PreH18 : (dir < 2)) (PreH19 : (0 <= pos)) (PreH20 : (pos < W)) (PreH21 : (0 <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH24 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH25 : (dp <> 0)) (PreH26 : (ndp <> 0)) (PreH27 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (TurtleLayerMeaning commands i changes current_table )) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH31 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (84 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 84) ”
.

Definition solver_safety_wit_43 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((c + flip ) <= changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= i)) (PreH13 : (i < len)) (PreH14 : (0 <= c)) (PreH15 : (c <= changes)) (PreH16 : (0 <= dir)) (PreH17 : (dir < 2)) (PreH18 : (0 <= pos)) (PreH19 : (pos < W)) (PreH20 : (0 <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH23 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH24 : (dp <> 0)) (PreH25 : (ndp <> 0)) (PreH26 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (TurtleLayerMeaning commands i changes current_table )) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH30 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (84 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 84) ”
.

Definition solver_safety_wit_44 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH2 : ((c + flip ) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Z) (commands)))) (PreH6 : (W = ((2 * len ) + 1 ))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH13 : (0 <= i)) (PreH14 : (i < len)) (PreH15 : (0 <= c)) (PreH16 : (c <= changes)) (PreH17 : (0 <= dir)) (PreH18 : (dir < 2)) (PreH19 : (0 <= pos)) (PreH20 : (pos < W)) (PreH21 : (0 <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH24 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH25 : (dp <> 0)) (PreH26 : (ndp <> 0)) (PreH27 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (TurtleLayerMeaning commands i changes current_table )) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH31 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_45 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH2 : ((c + flip ) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Z) (commands)))) (PreH6 : (W = ((2 * len ) + 1 ))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH13 : (0 <= i)) (PreH14 : (i < len)) (PreH15 : (0 <= c)) (PreH16 : (c <= changes)) (PreH17 : (0 <= dir)) (PreH18 : (dir < 2)) (PreH19 : (0 <= pos)) (PreH20 : (pos < W)) (PreH21 : (0 <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH24 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH25 : (dp <> 0)) (PreH26 : (ndp <> 0)) (PreH27 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (TurtleLayerMeaning commands i changes current_table )) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH31 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir = 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition solver_safety_wit_47 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir <> 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((pos + (-1) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + (-1) )) ”
.

Definition solver_safety_wit_48 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir <> 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_49 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir <> 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir = 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_51 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir = 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition solver_safety_wit_52 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir <> 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((pos + (-1) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + (-1) )) ”
.

Definition solver_safety_wit_53 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir <> 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_54 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir <> 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_55 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir = 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (Z.lxor dir 1))) (PreH2 : ((Z.lxor dir 1) < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (dir <= INT_MAX)) (PreH5 : (c <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (W <= INT_MAX)) (PreH9 : (len <= INT_MAX)) (PreH10 : (changes <= INT_MAX)) (PreH11 : (pos <= INT_MAX)) (PreH12 : (flip >= INT_MIN)) (PreH13 : (dir >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (O >= INT_MIN)) (PreH17 : (W >= INT_MIN)) (PreH18 : (len >= INT_MIN)) (PreH19 : (changes >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH22 : ((c + flip ) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Z) (commands)))) (PreH26 : (W = ((2 * len ) + 1 ))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH33 : (0 <= i)) (PreH34 : (i < len)) (PreH35 : (0 <= c)) (PreH36 : (c <= changes)) (PreH37 : (0 <= dir)) (PreH38 : (dir < 2)) (PreH39 : (0 <= pos)) (PreH40 : (pos < W)) (PreH41 : (0 <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH44 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH45 : (dp <> 0)) (PreH46 : (ndp <> 0)) (PreH47 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH48 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (TurtleLayerMeaning commands i changes current_table )) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH51 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_57 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (Z.lxor dir 1))) (PreH2 : ((Z.lxor dir 1) < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (dir <= INT_MAX)) (PreH5 : (c <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (W <= INT_MAX)) (PreH9 : (len <= INT_MAX)) (PreH10 : (changes <= INT_MAX)) (PreH11 : (pos <= INT_MAX)) (PreH12 : (flip >= INT_MIN)) (PreH13 : (dir >= INT_MIN)) (PreH14 : (c >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (O >= INT_MIN)) (PreH17 : (W >= INT_MIN)) (PreH18 : (len >= INT_MIN)) (PreH19 : (changes >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH22 : ((c + flip ) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Z) (commands)))) (PreH26 : (W = ((2 * len ) + 1 ))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH33 : (0 <= i)) (PreH34 : (i < len)) (PreH35 : (0 <= c)) (PreH36 : (c <= changes)) (PreH37 : (0 <= dir)) (PreH38 : (dir < 2)) (PreH39 : (0 <= pos)) (PreH40 : (pos < W)) (PreH41 : (0 <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH44 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH45 : (dp <> 0)) (PreH46 : (ndp <> 0)) (PreH47 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH48 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (TurtleLayerMeaning commands i changes current_table )) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH51 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_58 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= dir)) (PreH2 : (dir < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : ((pos + (-1) ) <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (pos >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : ((pos + (-1) ) >= INT_MIN)) (PreH23 : (dir <> 0)) (PreH24 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH25 : ((c + flip ) <= changes)) (PreH26 : (flip <= 1)) (PreH27 : (changes = n)) (PreH28 : (len = ((@Zlength Z) (commands)))) (PreH29 : (W = ((2 * len ) + 1 ))) (PreH30 : (O = len)) (PreH31 : (1 <= len)) (PreH32 : (len <= 100)) (PreH33 : (1 <= changes)) (PreH34 : (changes <= 50)) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH36 : (0 <= i)) (PreH37 : (i < len)) (PreH38 : (0 <= c)) (PreH39 : (c <= changes)) (PreH40 : (0 <= dir)) (PreH41 : (dir < 2)) (PreH42 : (0 <= pos)) (PreH43 : (pos < W)) (PreH44 : (0 <= flip)) (PreH45 : (flip <= 2)) (PreH46 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH47 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH48 : (dp <> 0)) (PreH49 : (ndp <> 0)) (PreH50 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH51 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (TurtleLayerMeaning commands i changes current_table )) (PreH53 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH54 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_59 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= dir)) (PreH2 : (dir < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : ((pos + 1 ) <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (pos >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : ((pos + 1 ) >= INT_MIN)) (PreH23 : (dir = 0)) (PreH24 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH25 : ((c + flip ) <= changes)) (PreH26 : (flip <= 1)) (PreH27 : (changes = n)) (PreH28 : (len = ((@Zlength Z) (commands)))) (PreH29 : (W = ((2 * len ) + 1 ))) (PreH30 : (O = len)) (PreH31 : (1 <= len)) (PreH32 : (len <= 100)) (PreH33 : (1 <= changes)) (PreH34 : (changes <= 50)) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH36 : (0 <= i)) (PreH37 : (i < len)) (PreH38 : (0 <= c)) (PreH39 : (c <= changes)) (PreH40 : (0 <= dir)) (PreH41 : (dir < 2)) (PreH42 : (0 <= pos)) (PreH43 : (pos < W)) (PreH44 : (0 <= flip)) (PreH45 : (flip <= 2)) (PreH46 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH47 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH48 : (dp <> 0)) (PreH49 : (ndp <> 0)) (PreH50 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH51 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (TurtleLayerMeaning commands i changes current_table )) (PreH53 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH54 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_60 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= dir)) (PreH2 : (dir < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : ((pos + (-1) ) <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (pos >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : ((pos + (-1) ) >= INT_MIN)) (PreH23 : (dir <> 0)) (PreH24 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH25 : ((c + flip ) <= changes)) (PreH26 : (flip <= 1)) (PreH27 : (changes = n)) (PreH28 : (len = ((@Zlength Z) (commands)))) (PreH29 : (W = ((2 * len ) + 1 ))) (PreH30 : (O = len)) (PreH31 : (1 <= len)) (PreH32 : (len <= 100)) (PreH33 : (1 <= changes)) (PreH34 : (changes <= 50)) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH36 : (0 <= i)) (PreH37 : (i < len)) (PreH38 : (0 <= c)) (PreH39 : (c <= changes)) (PreH40 : (0 <= dir)) (PreH41 : (dir < 2)) (PreH42 : (0 <= pos)) (PreH43 : (pos < W)) (PreH44 : (0 <= flip)) (PreH45 : (flip <= 2)) (PreH46 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH47 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH48 : (dp <> 0)) (PreH49 : (ndp <> 0)) (PreH50 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH51 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (TurtleLayerMeaning commands i changes current_table )) (PreH53 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH54 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_61 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= dir)) (PreH2 : (dir < 2)) (PreH3 : (flip <= INT_MAX)) (PreH4 : (pos <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : ((pos + 1 ) <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (pos >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : ((pos + 1 ) >= INT_MIN)) (PreH23 : (dir = 0)) (PreH24 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH25 : ((c + flip ) <= changes)) (PreH26 : (flip <= 1)) (PreH27 : (changes = n)) (PreH28 : (len = ((@Zlength Z) (commands)))) (PreH29 : (W = ((2 * len ) + 1 ))) (PreH30 : (O = len)) (PreH31 : (1 <= len)) (PreH32 : (len <= 100)) (PreH33 : (1 <= changes)) (PreH34 : (changes <= 50)) (PreH35 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH36 : (0 <= i)) (PreH37 : (i < len)) (PreH38 : (0 <= c)) (PreH39 : (c <= changes)) (PreH40 : (0 <= dir)) (PreH41 : (dir < 2)) (PreH42 : (0 <= pos)) (PreH43 : (pos < W)) (PreH44 : (0 <= flip)) (PreH45 : (flip <= 2)) (PreH46 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH47 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH48 : (dp <> 0)) (PreH49 : (ndp <> 0)) (PreH50 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH51 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (TurtleLayerMeaning commands i changes current_table )) (PreH53 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH54 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_62 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos < 0)) (PreH2 : (0 <= (Z.lxor dir 1))) (PreH3 : ((Z.lxor dir 1) < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : (pos <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (dir >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (O >= INT_MIN)) (PreH18 : (W >= INT_MIN)) (PreH19 : (len >= INT_MIN)) (PreH20 : (changes >= INT_MIN)) (PreH21 : (pos >= INT_MIN)) (PreH22 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH23 : ((c + flip ) <= changes)) (PreH24 : (flip <= 1)) (PreH25 : (changes = n)) (PreH26 : (len = ((@Zlength Z) (commands)))) (PreH27 : (W = ((2 * len ) + 1 ))) (PreH28 : (O = len)) (PreH29 : (1 <= len)) (PreH30 : (len <= 100)) (PreH31 : (1 <= changes)) (PreH32 : (changes <= 50)) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH34 : (0 <= i)) (PreH35 : (i < len)) (PreH36 : (0 <= c)) (PreH37 : (c <= changes)) (PreH38 : (0 <= dir)) (PreH39 : (dir < 2)) (PreH40 : (0 <= pos)) (PreH41 : (pos < W)) (PreH42 : (0 <= flip)) (PreH43 : (flip <= 2)) (PreH44 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH45 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH46 : (dp <> 0)) (PreH47 : (ndp <> 0)) (PreH48 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH50 : (TurtleLayerMeaning commands i changes current_table )) (PreH51 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH52 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ False ”
.

Definition solver_safety_wit_63 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos < 0)) (PreH2 : (0 <= (Z.lxor dir 1))) (PreH3 : ((Z.lxor dir 1) < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (dir <= INT_MAX)) (PreH6 : (c <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (O <= INT_MAX)) (PreH9 : (W <= INT_MAX)) (PreH10 : (len <= INT_MAX)) (PreH11 : (changes <= INT_MAX)) (PreH12 : (pos <= INT_MAX)) (PreH13 : (flip >= INT_MIN)) (PreH14 : (dir >= INT_MIN)) (PreH15 : (c >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : (O >= INT_MIN)) (PreH18 : (W >= INT_MIN)) (PreH19 : (len >= INT_MIN)) (PreH20 : (changes >= INT_MIN)) (PreH21 : (pos >= INT_MIN)) (PreH22 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH23 : ((c + flip ) <= changes)) (PreH24 : (flip <= 1)) (PreH25 : (changes = n)) (PreH26 : (len = ((@Zlength Z) (commands)))) (PreH27 : (W = ((2 * len ) + 1 ))) (PreH28 : (O = len)) (PreH29 : (1 <= len)) (PreH30 : (len <= 100)) (PreH31 : (1 <= changes)) (PreH32 : (changes <= 50)) (PreH33 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH34 : (0 <= i)) (PreH35 : (i < len)) (PreH36 : (0 <= c)) (PreH37 : (c <= changes)) (PreH38 : (0 <= dir)) (PreH39 : (dir < 2)) (PreH40 : (0 <= pos)) (PreH41 : (pos < W)) (PreH42 : (0 <= flip)) (PreH43 : (flip <= 2)) (PreH44 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH45 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH46 : (dp <> 0)) (PreH47 : (ndp <> 0)) (PreH48 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH50 : (TurtleLayerMeaning commands i changes current_table )) (PreH51 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH52 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ False ”
.

Definition solver_safety_wit_64 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + 1 ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + 1 ) >= INT_MIN)) (PreH24 : (dir = 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ False ”
.

Definition solver_safety_wit_65 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + 1 ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + 1 ) >= INT_MIN)) (PreH24 : (dir = 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ False ”
.

Definition solver_safety_wit_66 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) >= W)) (PreH2 : ((pos + (-1) ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1) ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1) ) >= INT_MIN)) (PreH25 : (dir <> 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ False ”
.

Definition solver_safety_wit_67 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) >= W)) (PreH2 : ((pos + (-1) ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1) ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1) ) >= INT_MIN)) (PreH25 : (dir <> 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ False ”
.

Definition solver_safety_wit_68 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos >= W)) (PreH2 : (pos >= 0)) (PreH3 : (0 <= (Z.lxor dir 1))) (PreH4 : ((Z.lxor dir 1) < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : (pos <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : (pos >= INT_MIN)) (PreH23 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH24 : ((c + flip ) <= changes)) (PreH25 : (flip <= 1)) (PreH26 : (changes = n)) (PreH27 : (len = ((@Zlength Z) (commands)))) (PreH28 : (W = ((2 * len ) + 1 ))) (PreH29 : (O = len)) (PreH30 : (1 <= len)) (PreH31 : (len <= 100)) (PreH32 : (1 <= changes)) (PreH33 : (changes <= 50)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH35 : (0 <= i)) (PreH36 : (i < len)) (PreH37 : (0 <= c)) (PreH38 : (c <= changes)) (PreH39 : (0 <= dir)) (PreH40 : (dir < 2)) (PreH41 : (0 <= pos)) (PreH42 : (pos < W)) (PreH43 : (0 <= flip)) (PreH44 : (flip <= 2)) (PreH45 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH46 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH47 : (dp <> 0)) (PreH48 : (ndp <> 0)) (PreH49 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH50 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH51 : (TurtleLayerMeaning commands i changes current_table )) (PreH52 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH53 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ False ”
.

Definition solver_safety_wit_69 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos >= W)) (PreH2 : (pos >= 0)) (PreH3 : (0 <= (Z.lxor dir 1))) (PreH4 : ((Z.lxor dir 1) < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : (pos <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : (pos >= INT_MIN)) (PreH23 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH24 : ((c + flip ) <= changes)) (PreH25 : (flip <= 1)) (PreH26 : (changes = n)) (PreH27 : (len = ((@Zlength Z) (commands)))) (PreH28 : (W = ((2 * len ) + 1 ))) (PreH29 : (O = len)) (PreH30 : (1 <= len)) (PreH31 : (len <= 100)) (PreH32 : (1 <= changes)) (PreH33 : (changes <= 50)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH35 : (0 <= i)) (PreH36 : (i < len)) (PreH37 : (0 <= c)) (PreH38 : (c <= changes)) (PreH39 : (0 <= dir)) (PreH40 : (dir < 2)) (PreH41 : (0 <= pos)) (PreH42 : (pos < W)) (PreH43 : (0 <= flip)) (PreH44 : (flip <= 2)) (PreH45 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH46 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH47 : (dp <> 0)) (PreH48 : (ndp <> 0)) (PreH49 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH50 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH51 : (TurtleLayerMeaning commands i changes current_table )) (PreH52 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH53 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ False ”
.

Definition solver_safety_wit_70 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) ”
.

Definition solver_safety_wit_71 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) ”
.

Definition solver_safety_wit_72 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) ”
.

Definition solver_safety_wit_73 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) ”
.

Definition solver_safety_wit_74 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) ”
.

Definition solver_safety_wit_75 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) ”
.

Definition solver_safety_wit_76 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((((c + flip ) * 2 ) + dir ) * W ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((c + flip ) * 2 ) + dir ) * W )) ”
.

Definition solver_safety_wit_77 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((((c + flip ) * 2 ) + dir ) * W ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((c + flip ) * 2 ) + dir ) * W )) ”
.

Definition solver_safety_wit_78 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((((c + flip ) * 2 ) + dir ) * W ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((c + flip ) * 2 ) + dir ) * W )) ”
.

Definition solver_safety_wit_79 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((((c + flip ) * 2 ) + dir ) * W ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((c + flip ) * 2 ) + dir ) * W )) ”
.

Definition solver_safety_wit_80 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W )) ”
.

Definition solver_safety_wit_81 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W )) ”
.

Definition solver_safety_wit_82 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((c + flip ) * 2 ) + dir ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c + flip ) * 2 ) + dir )) ”
.

Definition solver_safety_wit_83 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((c + flip ) * 2 ) + dir ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c + flip ) * 2 ) + dir )) ”
.

Definition solver_safety_wit_84 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((c + flip ) * 2 ) + dir ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c + flip ) * 2 ) + dir )) ”
.

Definition solver_safety_wit_85 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((c + flip ) * 2 ) + dir ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c + flip ) * 2 ) + dir )) ”
.

Definition solver_safety_wit_86 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((c + flip ) * 2 ) + (Z.lxor dir 1) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c + flip ) * 2 ) + (Z.lxor dir 1) )) ”
.

Definition solver_safety_wit_87 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((((c + flip ) * 2 ) + (Z.lxor dir 1) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c + flip ) * 2 ) + (Z.lxor dir 1) )) ”
.

Definition solver_safety_wit_88 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((c + flip ) * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c + flip ) * 2 )) ”
.

Definition solver_safety_wit_89 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((c + flip ) * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c + flip ) * 2 )) ”
.

Definition solver_safety_wit_90 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((c + flip ) * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c + flip ) * 2 )) ”
.

Definition solver_safety_wit_91 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((c + flip ) * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c + flip ) * 2 )) ”
.

Definition solver_safety_wit_92 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((c + flip ) * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c + flip ) * 2 )) ”
.

Definition solver_safety_wit_93 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (((c + flip ) * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c + flip ) * 2 )) ”
.

Definition solver_safety_wit_94 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + flip ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + flip )) ”
.

Definition solver_safety_wit_95 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + flip ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + flip )) ”
.

Definition solver_safety_wit_96 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + flip ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + flip )) ”
.

Definition solver_safety_wit_97 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + flip ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + flip )) ”
.

Definition solver_safety_wit_98 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + flip ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + flip )) ”
.

Definition solver_safety_wit_99 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + flip ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + flip )) ”
.

Definition solver_safety_wit_100 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_101 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_102 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_103 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_104 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_105 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_106 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_107 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_108 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_109 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_110 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_111 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_112 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_113 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_114 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_115 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_116 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_117 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_118 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_119 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_120 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_121 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_122 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_123 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) (1) (next_table)) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_124 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_125 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_126 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_127 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_128 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_129 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_130 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_131 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_132 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((c + flip ) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= i)) (PreH13 : (i < len)) (PreH14 : (0 <= c)) (PreH15 : (c <= changes)) (PreH16 : (0 <= dir)) (PreH17 : (dir < 2)) (PreH18 : (0 <= pos)) (PreH19 : (pos < W)) (PreH20 : (0 <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH23 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH24 : (dp <> 0)) (PreH25 : (ndp <> 0)) (PreH26 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (TurtleLayerMeaning commands i changes current_table )) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((flip + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (flip + 1 )) ”
.

Definition solver_safety_wit_133 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((c + flip ) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= i)) (PreH13 : (i < len)) (PreH14 : (0 <= c)) (PreH15 : (c <= changes)) (PreH16 : (0 <= dir)) (PreH17 : (dir < 2)) (PreH18 : (0 <= pos)) (PreH19 : (pos < W)) (PreH20 : (0 <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH23 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH24 : (dp <> 0)) (PreH25 : (ndp <> 0)) (PreH26 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (TurtleLayerMeaning commands i changes current_table )) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_134 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos < W)) (PreH19 : (0 <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH22 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH23 : (dp <> 0)) (PreH24 : (ndp <> 0)) (PreH25 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (TurtleLayerMeaning commands i changes current_table )) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition solver_safety_wit_135 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos < W)) (PreH19 : (0 <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH22 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH23 : (dp <> 0)) (PreH24 : (ndp <> 0)) (PreH25 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (TurtleLayerMeaning commands i changes current_table )) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_136 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) = 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition solver_safety_wit_137 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) = 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_138 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH20 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH21 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands i changes current_table )) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((dir + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (dir + 1 )) ”
.

Definition solver_safety_wit_139 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH20 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH21 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands i changes current_table )) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_140 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_141 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_142 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= i)) (PreH11 : (i < len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (TurtleLayerMeaning commands i changes current_table )) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1 ) * 2 ) * W ) * 2 ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> ndp)
  **  ((( &( "ndp" ) )) # Ptr  |-> dp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_143 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= i)) (PreH11 : (i < len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (TurtleLayerMeaning commands i changes current_table )) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1 ) * 2 ) * W ) * 2 ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> ndp)
  **  ((( &( "ndp" ) )) # Ptr  |-> dp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_144 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (dp <> 0)) (PreH11 : (ndp <> 0)) (PreH12 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH13 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH14 : (TurtleLayerMeaning commands len changes final_table )),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_145 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (dp <> 0)) (PreH11 : (ndp <> 0)) (PreH12 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH13 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH14 : (TurtleLayerMeaning commands len changes final_table )),
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_146 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= (changes + 1 ))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands len changes final_table )) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((changes - c ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (changes - c )) ”
.

Definition solver_safety_wit_147 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= (changes + 1 ))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands len changes final_table )) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_148 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= (changes + 1 ))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands len changes final_table )) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_149 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) = 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_150 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= c)) (PreH11 : (c <= changes)) (PreH12 : (0 <= d)) (PreH13 : (d <= 2)) (PreH14 : ((Z.land (changes - c ) 1) = 0)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= len)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands len changes final_table )) (PreH22 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_151 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_152 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (((((c * 2 ) + d ) * W ) + p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((c * 2 ) + d ) * W ) + p )) ”
.

Definition solver_safety_wit_153 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((((c * 2 ) + d ) * W ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((c * 2 ) + d ) * W )) ”
.

Definition solver_safety_wit_154 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (((c * 2 ) + d ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((c * 2 ) + d )) ”
.

Definition solver_safety_wit_155 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((c * 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c * 2 )) ”
.

Definition solver_safety_wit_156 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_157 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH36 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  ((( &( "x" ) )) # Int  |->_)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((p - O ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p - O )) ”
.

Definition solver_safety_wit_158 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> retval)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_159 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> retval)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_160 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> retval)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_161 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> retval)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_162 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_163 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_164 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_165 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_166 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH36 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) = 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_167 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH36 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) = 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_168 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d < 2)) (PreH15 : (0 <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c ) 1) = 0)) (PreH18 : (0 <= ans)) (PreH19 : (ans <= len)) (PreH20 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH21 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands len changes final_table )) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_169 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d < 2)) (PreH15 : (0 <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c ) 1) = 0)) (PreH18 : (0 <= ans)) (PreH19 : (ans <= len)) (PreH20 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH21 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands len changes final_table )) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_170 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_171 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_172 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) <> 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ ((c + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (c + 1 )) ”
.

Definition solver_safety_wit_173 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) <> 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@replace_Znth Z) (((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval )) (1) (((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))))) )
  **  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
|--
  EX (current_table: (@list Z))  (spare_table: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (retval = ((@Zlength Z) (commands))) ”
  &&  “ (((2 * retval ) + 1 ) = ((2 * retval ) + 1 )) ”
  &&  “ (retval = retval) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < retval)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (0 <= (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  “ ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) <= INT_MAX) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval_3 <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  “ (TurtleLayerMeaning commands 0 changes current_table ) ”
  &&  (CharArray.full s (retval + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) current_table )
  **  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) spare_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  TT && emp 
|--
  “ (TurtleLayerMeaning commands 0 n ((@replace_Znth Z) (((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval )) (1) (((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))))) ) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))))) = (((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval )) (1) (((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))))))) = (((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (TurtleLayerMeaning commands 0 n ((@replace_Znth Z) (((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval )) (1) (((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))))) )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (((@Zlength Z) (((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))))) = (((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (((@Zlength Z) (((@replace_Znth Z) (((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval )) (1) (((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))))))) = (((n + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))
.

Definition solver_entail_wit_2 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * W ))) )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  EX (current_table_2: (@list Z))  (next_table: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (changes + 1 )) ”
  &&  “ (0 <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((4 * 0 ) * W ) next_table ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((4 * 0 ) * ((2 * len ) + 1 ) ) ((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))) ) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  (TurtleNextPrefix commands i n ((4 * 0 ) * ((2 * len ) + 1 ) ) ((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))) )
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  (((@Zlength Z) (((@repeat_Z Z) (0) ((((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_3 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dp: Z) (ndp: Z)  (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= (changes + 1 ))) (PreH15 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH16 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands i changes current_table )) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c ) * W ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + 0 ) * W ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dp: Z) (ndp: Z)  (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= (changes + 1 ))) (PreH15 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH16 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands i changes current_table )) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c ) * W ) next_table )),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * (((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dp: Z) (ndp: Z)  (PreH1 : (c <= changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= (changes + 1 ))) (PreH15 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH16 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands i changes current_table )) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c ) * W ) next_table )),
  (TurtleNextPrefix commands i n (2 * (((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) ) next_table )
.

Definition solver_entail_wit_4 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= W) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (0 <= ((((c * 2 ) + dir ) * W ) + 0 )) ”
  &&  “ (((((c * 2 ) + dir ) * W ) + 0 ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + 0 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + 0 ) ) next_table ) ”
  &&  “ (((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + 0 ) <= (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  (TurtleNextPrefix commands i n (2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + 0 ) ) next_table )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  (((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + 0 ) <= (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_5 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos < W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH20 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH21 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands i changes current_table )) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= ((((c * 2 ) + dir ) * W ) + pos )) ”
  &&  “ (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (pos < W) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= W) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (0 <= ((((c * 2 ) + dir ) * W ) + pos )) ”
  &&  “ (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table ) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : (pos >= INT_MIN)) (PreH10 : (dir >= INT_MIN)) (PreH11 : (c >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (O >= INT_MIN)) (PreH14 : (W >= INT_MIN)) (PreH15 : (len >= INT_MIN)) (PreH16 : (changes >= INT_MIN)) (PreH17 : (pos < W)) (PreH18 : (changes = n)) (PreH19 : (len = ((@Zlength Z) (commands)))) (PreH20 : (W = ((2 * len ) + 1 ))) (PreH21 : (O = len)) (PreH22 : (1 <= len)) (PreH23 : (len <= 100)) (PreH24 : (1 <= changes)) (PreH25 : (changes <= 50)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH27 : (0 <= i)) (PreH28 : (i < len)) (PreH29 : (0 <= c)) (PreH30 : (c <= changes)) (PreH31 : (0 <= dir)) (PreH32 : (dir < 2)) (PreH33 : (0 <= pos)) (PreH34 : (pos <= W)) (PreH35 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH36 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH37 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH38 : (dp <> 0)) (PreH39 : (ndp <> 0)) (PreH40 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH41 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH42 : (TurtleLayerMeaning commands i changes current_table )) (PreH43 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  TT && emp 
|--
  “ (((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : (pos >= INT_MIN)) (PreH10 : (dir >= INT_MIN)) (PreH11 : (c >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (O >= INT_MIN)) (PreH14 : (W >= INT_MIN)) (PreH15 : (len >= INT_MIN)) (PreH16 : (changes >= INT_MIN)) (PreH17 : (pos < W)) (PreH18 : (changes = n)) (PreH19 : (len = ((@Zlength Z) (commands)))) (PreH20 : (W = ((2 * len ) + 1 ))) (PreH21 : (O = len)) (PreH22 : (1 <= len)) (PreH23 : (len <= 100)) (PreH24 : (1 <= changes)) (PreH25 : (changes <= 50)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH27 : (0 <= i)) (PreH28 : (i < len)) (PreH29 : (0 <= c)) (PreH30 : (c <= changes)) (PreH31 : (0 <= dir)) (PreH32 : (dir < 2)) (PreH33 : (0 <= pos)) (PreH34 : (pos <= W)) (PreH35 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH36 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH37 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH38 : (dp <> 0)) (PreH39 : (ndp <> 0)) (PreH40 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH41 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH42 : (TurtleLayerMeaning commands i changes current_table )) (PreH43 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  (((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_6 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + 0 ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + 0 ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + 0 ) next_table )
.

Definition solver_entail_wit_7_1 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH2 : ((c + flip ) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Z) (commands)))) (PreH6 : (W = ((2 * len ) + 1 ))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH13 : (0 <= i)) (PreH14 : (i < len)) (PreH15 : (0 <= c)) (PreH16 : (c <= changes)) (PreH17 : (0 <= dir)) (PreH18 : (dir < 2)) (PreH19 : (0 <= pos)) (PreH20 : (pos < W)) (PreH21 : (0 <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH24 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH25 : (dp <> 0)) (PreH26 : (ndp <> 0)) (PreH27 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (TurtleLayerMeaning commands i changes current_table )) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH31 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (Z.lxor dir 1)) ”
  &&  “ ((Z.lxor dir 1) < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH22 : ((c + flip ) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Z) (commands)))) (PreH26 : (W = ((2 * len ) + 1 ))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH33 : (0 <= i)) (PreH34 : (i < len)) (PreH35 : (0 <= c)) (PreH36 : (c <= changes)) (PreH37 : (0 <= dir)) (PreH38 : (dir < 2)) (PreH39 : (0 <= pos)) (PreH40 : (pos < W)) (PreH41 : (0 <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH44 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH45 : (dp <> 0)) (PreH46 : (ndp <> 0)) (PreH47 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH48 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (TurtleLayerMeaning commands i changes current_table )) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH51 : (flip <> 0)),
  TT && emp 
|--
  “ ((Z.lxor dir 1) < 2) ”
  &&  “ (0 <= (Z.lxor dir 1)) ”
  &&  emp
).

Definition solver_entail_wit_7_1_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH22 : ((c + flip ) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Z) (commands)))) (PreH26 : (W = ((2 * len ) + 1 ))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH33 : (0 <= i)) (PreH34 : (i < len)) (PreH35 : (0 <= c)) (PreH36 : (c <= changes)) (PreH37 : (0 <= dir)) (PreH38 : (dir < 2)) (PreH39 : (0 <= pos)) (PreH40 : (pos < W)) (PreH41 : (0 <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH44 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH45 : (dp <> 0)) (PreH46 : (ndp <> 0)) (PreH47 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH48 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (TurtleLayerMeaning commands i changes current_table )) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH51 : (flip <> 0)),
  ((Z.lxor dir 1) < 2)
.

Definition solver_entail_wit_7_1_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH22 : ((c + flip ) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Z) (commands)))) (PreH26 : (W = ((2 * len ) + 1 ))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH33 : (0 <= i)) (PreH34 : (i < len)) (PreH35 : (0 <= c)) (PreH36 : (c <= changes)) (PreH37 : (0 <= dir)) (PreH38 : (dir < 2)) (PreH39 : (0 <= pos)) (PreH40 : (pos < W)) (PreH41 : (0 <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH44 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH45 : (dp <> 0)) (PreH46 : (ndp <> 0)) (PreH47 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH48 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (TurtleLayerMeaning commands i changes current_table )) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH51 : (flip <> 0)),
  (0 <= (Z.lxor dir 1))
.

Definition solver_entail_wit_7_2 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH2 : ((c + flip ) <= changes)) (PreH3 : (flip <= 1)) (PreH4 : (changes = n)) (PreH5 : (len = ((@Zlength Z) (commands)))) (PreH6 : (W = ((2 * len ) + 1 ))) (PreH7 : (O = len)) (PreH8 : (1 <= len)) (PreH9 : (len <= 100)) (PreH10 : (1 <= changes)) (PreH11 : (changes <= 50)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH13 : (0 <= i)) (PreH14 : (i < len)) (PreH15 : (0 <= c)) (PreH16 : (c <= changes)) (PreH17 : (0 <= dir)) (PreH18 : (dir < 2)) (PreH19 : (0 <= pos)) (PreH20 : (pos < W)) (PreH21 : (0 <= flip)) (PreH22 : (flip <= 2)) (PreH23 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH24 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH25 : (dp <> 0)) (PreH26 : (ndp <> 0)) (PreH27 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (TurtleLayerMeaning commands i changes current_table )) (PreH30 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH31 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (Z.lxor dir 1)) ”
  &&  “ ((Z.lxor dir 1) < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH22 : ((c + flip ) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Z) (commands)))) (PreH26 : (W = ((2 * len ) + 1 ))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH33 : (0 <= i)) (PreH34 : (i < len)) (PreH35 : (0 <= c)) (PreH36 : (c <= changes)) (PreH37 : (0 <= dir)) (PreH38 : (dir < 2)) (PreH39 : (0 <= pos)) (PreH40 : (pos < W)) (PreH41 : (0 <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH44 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH45 : (dp <> 0)) (PreH46 : (ndp <> 0)) (PreH47 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH48 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (TurtleLayerMeaning commands i changes current_table )) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH51 : (flip = 0)),
  TT && emp 
|--
  “ ((Z.lxor dir 1) < 2) ”
  &&  “ (0 <= (Z.lxor dir 1)) ”
  &&  emp
).

Definition solver_entail_wit_7_2_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH22 : ((c + flip ) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Z) (commands)))) (PreH26 : (W = ((2 * len ) + 1 ))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH33 : (0 <= i)) (PreH34 : (i < len)) (PreH35 : (0 <= c)) (PreH36 : (c <= changes)) (PreH37 : (0 <= dir)) (PreH38 : (dir < 2)) (PreH39 : (0 <= pos)) (PreH40 : (pos < W)) (PreH41 : (0 <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH44 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH45 : (dp <> 0)) (PreH46 : (ndp <> 0)) (PreH47 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH48 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (TurtleLayerMeaning commands i changes current_table )) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH51 : (flip = 0)),
  ((Z.lxor dir 1) < 2)
.

Definition solver_entail_wit_7_2_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip <= INT_MAX)) (PreH2 : (dir <= INT_MAX)) (PreH3 : (c <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : ((Z.lxor dir 1) <= INT_MAX)) (PreH10 : (pos <= INT_MAX)) (PreH11 : (flip >= INT_MIN)) (PreH12 : (dir >= INT_MIN)) (PreH13 : (c >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (O >= INT_MIN)) (PreH16 : (W >= INT_MIN)) (PreH17 : (len >= INT_MIN)) (PreH18 : (changes >= INT_MIN)) (PreH19 : ((Z.lxor dir 1) >= INT_MIN)) (PreH20 : (pos >= INT_MIN)) (PreH21 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH22 : ((c + flip ) <= changes)) (PreH23 : (flip <= 1)) (PreH24 : (changes = n)) (PreH25 : (len = ((@Zlength Z) (commands)))) (PreH26 : (W = ((2 * len ) + 1 ))) (PreH27 : (O = len)) (PreH28 : (1 <= len)) (PreH29 : (len <= 100)) (PreH30 : (1 <= changes)) (PreH31 : (changes <= 50)) (PreH32 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH33 : (0 <= i)) (PreH34 : (i < len)) (PreH35 : (0 <= c)) (PreH36 : (c <= changes)) (PreH37 : (0 <= dir)) (PreH38 : (dir < 2)) (PreH39 : (0 <= pos)) (PreH40 : (pos < W)) (PreH41 : (0 <= flip)) (PreH42 : (flip <= 2)) (PreH43 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH44 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH45 : (dp <> 0)) (PreH46 : (ndp <> 0)) (PreH47 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH48 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH49 : (TurtleLayerMeaning commands i changes current_table )) (PreH50 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH51 : (flip = 0)),
  (0 <= (Z.lxor dir 1))
.

Definition solver_entail_wit_7_3 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir <> 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + (-1) ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + (-1) ) >= INT_MIN) ”
  &&  “ (dir <> 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
.

Definition solver_entail_wit_7_4 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir = 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip <> 0)),
  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + 1 ) >= INT_MIN) ”
  &&  “ (dir = 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
.

Definition solver_entail_wit_7_5 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir <> 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + (-1) ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + (-1) ) >= INT_MIN) ”
  &&  “ (dir <> 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
.

Definition solver_entail_wit_7_6 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir = 0)) (PreH2 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH3 : ((c + flip ) <= changes)) (PreH4 : (flip <= 1)) (PreH5 : (changes = n)) (PreH6 : (len = ((@Zlength Z) (commands)))) (PreH7 : (W = ((2 * len ) + 1 ))) (PreH8 : (O = len)) (PreH9 : (1 <= len)) (PreH10 : (len <= 100)) (PreH11 : (1 <= changes)) (PreH12 : (changes <= 50)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH14 : (0 <= i)) (PreH15 : (i < len)) (PreH16 : (0 <= c)) (PreH17 : (c <= changes)) (PreH18 : (0 <= dir)) (PreH19 : (dir < 2)) (PreH20 : (0 <= pos)) (PreH21 : (pos < W)) (PreH22 : (0 <= flip)) (PreH23 : (flip <= 2)) (PreH24 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH25 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH26 : (dp <> 0)) (PreH27 : (ndp <> 0)) (PreH28 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH29 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH30 : (TurtleLayerMeaning commands i changes current_table )) (PreH31 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH32 : (flip = 0)),
  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + 1 ) >= INT_MIN) ”
  &&  “ (dir = 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
.

Definition solver_entail_wit_8_1 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos < W)) (PreH2 : (pos >= 0)) (PreH3 : (0 <= (Z.lxor dir 1))) (PreH4 : ((Z.lxor dir 1) < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : (pos <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : (pos >= INT_MIN)) (PreH23 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH24 : ((c + flip ) <= changes)) (PreH25 : (flip <= 1)) (PreH26 : (changes = n)) (PreH27 : (len = ((@Zlength Z) (commands)))) (PreH28 : (W = ((2 * len ) + 1 ))) (PreH29 : (O = len)) (PreH30 : (1 <= len)) (PreH31 : (len <= 100)) (PreH32 : (1 <= changes)) (PreH33 : (changes <= 50)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH35 : (0 <= i)) (PreH36 : (i < len)) (PreH37 : (0 <= c)) (PreH38 : (c <= changes)) (PreH39 : (0 <= dir)) (PreH40 : (dir < 2)) (PreH41 : (0 <= pos)) (PreH42 : (pos < W)) (PreH43 : (0 <= flip)) (PreH44 : (flip <= 2)) (PreH45 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH46 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH47 : (dp <> 0)) (PreH48 : (ndp <> 0)) (PreH49 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH50 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH51 : (TurtleLayerMeaning commands i changes current_table )) (PreH52 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH53 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) ”
  &&  “ ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (pos < W) ”
  &&  “ (pos >= 0) ”
  &&  “ (0 <= (Z.lxor dir 1)) ”
  &&  “ ((Z.lxor dir 1) < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 84)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.lxor dir 1) <= INT_MAX)) (PreH2 : ((Z.lxor dir 1) >= INT_MIN)) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  TT && emp 
|--
  “ ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_1_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.lxor dir 1) <= INT_MAX)) (PreH2 : ((Z.lxor dir 1) >= INT_MIN)) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_8_2 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos < W)) (PreH2 : (pos >= 0)) (PreH3 : (0 <= (Z.lxor dir 1))) (PreH4 : ((Z.lxor dir 1) < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : (pos <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (dir >= INT_MIN)) (PreH16 : (c >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (O >= INT_MIN)) (PreH19 : (W >= INT_MIN)) (PreH20 : (len >= INT_MIN)) (PreH21 : (changes >= INT_MIN)) (PreH22 : (pos >= INT_MIN)) (PreH23 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH24 : ((c + flip ) <= changes)) (PreH25 : (flip <= 1)) (PreH26 : (changes = n)) (PreH27 : (len = ((@Zlength Z) (commands)))) (PreH28 : (W = ((2 * len ) + 1 ))) (PreH29 : (O = len)) (PreH30 : (1 <= len)) (PreH31 : (len <= 100)) (PreH32 : (1 <= changes)) (PreH33 : (changes <= 50)) (PreH34 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH35 : (0 <= i)) (PreH36 : (i < len)) (PreH37 : (0 <= c)) (PreH38 : (c <= changes)) (PreH39 : (0 <= dir)) (PreH40 : (dir < 2)) (PreH41 : (0 <= pos)) (PreH42 : (pos < W)) (PreH43 : (0 <= flip)) (PreH44 : (flip <= 2)) (PreH45 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH46 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH47 : (dp <> 0)) (PreH48 : (ndp <> 0)) (PreH49 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH50 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH51 : (TurtleLayerMeaning commands i changes current_table )) (PreH52 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH53 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) ”
  &&  “ ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (pos < W) ”
  &&  “ (pos >= 0) ”
  &&  “ (0 <= (Z.lxor dir 1)) ”
  &&  “ ((Z.lxor dir 1) < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> (Z.lxor dir 1))
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> pos)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.lxor dir 1) <= INT_MAX)) (PreH2 : ((Z.lxor dir 1) >= INT_MIN)) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  TT && emp 
|--
  “ ((((((c + 0 ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_2_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.lxor dir 1) <= INT_MAX)) (PreH2 : ((Z.lxor dir 1) >= INT_MIN)) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  ((((((c + 0 ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_8_3 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < W)) (PreH2 : ((pos + (-1) ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1) ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1) ) >= INT_MIN)) (PreH25 : (dir <> 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) ”
  &&  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((pos + (-1) ) < W) ”
  &&  “ ((pos + (-1) ) >= 0) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + (-1) ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + (-1) ) >= INT_MIN) ”
  &&  “ (dir <> 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < W)) (PreH2 : ((pos + (-1) ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1) ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1) ) >= INT_MIN)) (PreH25 : (dir <> 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  TT && emp 
|--
  “ ((((((c + flip ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_3_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < W)) (PreH2 : ((pos + (-1) ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1) ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1) ) >= INT_MIN)) (PreH25 : (dir <> 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  ((((((c + flip ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_8_4 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) < W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) ”
  &&  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((pos + 1 ) < W) ”
  &&  “ ((pos + 1 ) >= 0) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + 1 ) >= INT_MIN) ”
  &&  “ (dir = 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> 70)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) < W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  TT && emp 
|--
  “ ((((((c + flip ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_4_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) < W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  ((((((c + flip ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_8_5 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < W)) (PreH2 : ((pos + (-1) ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1) ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1) ) >= INT_MIN)) (PreH25 : (dir <> 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) ”
  &&  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((pos + (-1) ) < W) ”
  &&  “ ((pos + (-1) ) >= 0) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + (-1) ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + (-1) ) >= INT_MIN) ”
  &&  “ (dir <> 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + (-1) ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < W)) (PreH2 : ((pos + (-1) ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1) ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1) ) >= INT_MIN)) (PreH25 : (dir <> 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  TT && emp 
|--
  “ ((((((c + 0 ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_5_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < W)) (PreH2 : ((pos + (-1) ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + (-1) ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + (-1) ) >= INT_MIN)) (PreH25 : (dir <> 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  ((((((c + 0 ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_8_6 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) < W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) ”
  &&  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((pos + 1 ) < W) ”
  &&  “ ((pos + 1 ) >= 0) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + 1 ) >= INT_MIN) ”
  &&  “ (dir = 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "flip" ) )) # Int  |-> flip)
  **  ((( &( "nd" ) )) # Int  |-> dir)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "np" ) )) # Int  |-> (pos + 1 ))
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "cmd" ) )) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "dir" ) )) # Int  |-> dir)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) < W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  TT && emp 
|--
  “ ((((((c + 0 ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_8_6_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) < W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  ((((((c + 0 ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_9_1 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) (1) (next_table)) )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos )) (1) (next_table)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_9_1_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos )) (1) (next_table)) )
.

Definition solver_entail_wit_9_1_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_9_2 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) (1) (next_table)) )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) ((@replace_Znth Z) ((((((c + 0 ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos )) (1) (next_table)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((((c + 0 ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_9_2_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) ((@replace_Znth Z) ((((((c + 0 ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos )) (1) (next_table)) )
.

Definition solver_entail_wit_9_2_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((((((c + 0 ) * 2 ) + (Z.lxor dir 1) ) * ((2 * len ) + 1 ) ) + pos )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_9_3 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) (1) (next_table)) )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) )) (1) (next_table)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_9_3_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) )) (1) (next_table)) )
.

Definition solver_entail_wit_9_3_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_9_4 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) (1) (next_table)) )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) )) (1) (next_table)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((((c + flip ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_9_4_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) )) (1) (next_table)) )
.

Definition solver_entail_wit_9_4_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((((((c + flip ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_9_5 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) (1) (next_table)) )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) ((@replace_Znth Z) ((((((c + 0 ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) )) (1) (next_table)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((((c + 0 ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_9_5_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) ((@replace_Znth Z) ((((((c + 0 ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) )) (1) (next_table)) )
.

Definition solver_entail_wit_9_5_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((((((c + 0 ) * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + (-1) ) )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_9_6 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) ((@replace_Znth Z) ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) (1) (next_table)) )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) ((@replace_Znth Z) ((((((c + 0 ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) )) (1) (next_table)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) ((((((c + 0 ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_9_6_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) ((@replace_Znth Z) ((((((c + 0 ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) )) (1) (next_table)) )
.

Definition solver_entail_wit_9_6_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (((@Zlength Z) (((@replace_Znth Z) ((((((c + 0 ) * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + (pos + 1 ) )) (1) (next_table)))) = (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_9_7 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_9_7_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) next_table )
.

Definition solver_entail_wit_9_8 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_9_8_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + (-1) ) < 0)) (PreH2 : (0 <= dir)) (PreH3 : (dir < 2)) (PreH4 : (flip <= INT_MAX)) (PreH5 : (pos <= INT_MAX)) (PreH6 : (dir <= INT_MAX)) (PreH7 : (c <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (O <= INT_MAX)) (PreH10 : (W <= INT_MAX)) (PreH11 : (len <= INT_MAX)) (PreH12 : (changes <= INT_MAX)) (PreH13 : ((pos + (-1) ) <= INT_MAX)) (PreH14 : (flip >= INT_MIN)) (PreH15 : (pos >= INT_MIN)) (PreH16 : (dir >= INT_MIN)) (PreH17 : (c >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (O >= INT_MIN)) (PreH20 : (W >= INT_MIN)) (PreH21 : (len >= INT_MIN)) (PreH22 : (changes >= INT_MIN)) (PreH23 : ((pos + (-1) ) >= INT_MIN)) (PreH24 : (dir <> 0)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) next_table )
.

Definition solver_entail_wit_9_9 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_9_9_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip <> 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) next_table )
.

Definition solver_entail_wit_9_10 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_9_10_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((pos + 1 ) >= W)) (PreH2 : ((pos + 1 ) >= 0)) (PreH3 : (0 <= dir)) (PreH4 : (dir < 2)) (PreH5 : (flip <= INT_MAX)) (PreH6 : (pos <= INT_MAX)) (PreH7 : (dir <= INT_MAX)) (PreH8 : (c <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (O <= INT_MAX)) (PreH11 : (W <= INT_MAX)) (PreH12 : (len <= INT_MAX)) (PreH13 : (changes <= INT_MAX)) (PreH14 : ((pos + 1 ) <= INT_MAX)) (PreH15 : (flip >= INT_MIN)) (PreH16 : (pos >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : ((pos + 1 ) >= INT_MIN)) (PreH25 : (dir = 0)) (PreH26 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH27 : ((c + flip ) <= changes)) (PreH28 : (flip <= 1)) (PreH29 : (changes = n)) (PreH30 : (len = ((@Zlength Z) (commands)))) (PreH31 : (W = ((2 * len ) + 1 ))) (PreH32 : (O = len)) (PreH33 : (1 <= len)) (PreH34 : (len <= 100)) (PreH35 : (1 <= changes)) (PreH36 : (changes <= 50)) (PreH37 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH38 : (0 <= i)) (PreH39 : (i < len)) (PreH40 : (0 <= c)) (PreH41 : (c <= changes)) (PreH42 : (0 <= dir)) (PreH43 : (dir < 2)) (PreH44 : (0 <= pos)) (PreH45 : (pos < W)) (PreH46 : (0 <= flip)) (PreH47 : (flip <= 2)) (PreH48 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH49 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH50 : (dp <> 0)) (PreH51 : (ndp <> 0)) (PreH52 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH54 : (TurtleLayerMeaning commands i changes current_table )) (PreH55 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH56 : (flip = 0)),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) + pos ) ) + (0 + 1 ) ) next_table )
.

Definition solver_entail_wit_9_11 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((c + flip ) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= i)) (PreH13 : (i < len)) (PreH14 : (0 <= c)) (PreH15 : (c <= changes)) (PreH16 : (0 <= dir)) (PreH17 : (dir < 2)) (PreH18 : (0 <= pos)) (PreH19 : (pos < W)) (PreH20 : (0 <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH23 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH24 : (dp <> 0)) (PreH25 : (ndp <> 0)) (PreH26 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (TurtleLayerMeaning commands i changes current_table )) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= (flip + 1 )) ”
  &&  “ ((flip + 1 ) <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table_2 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + (flip + 1 ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((c + flip ) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= i)) (PreH13 : (i < len)) (PreH14 : (0 <= c)) (PreH15 : (c <= changes)) (PreH16 : (0 <= dir)) (PreH17 : (dir < 2)) (PreH18 : (0 <= pos)) (PreH19 : (pos < W)) (PreH20 : (0 <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH23 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH24 : (dp <> 0)) (PreH25 : (ndp <> 0)) (PreH26 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (TurtleLayerMeaning commands i changes current_table )) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_9_11_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((c + flip ) > changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= i)) (PreH13 : (i < len)) (PreH14 : (0 <= c)) (PreH15 : (c <= changes)) (PreH16 : (0 <= dir)) (PreH17 : (dir < 2)) (PreH18 : (0 <= pos)) (PreH19 : (pos < W)) (PreH20 : (0 <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH23 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH24 : (dp <> 0)) (PreH25 : (ndp <> 0)) (PreH26 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (TurtleLayerMeaning commands i changes current_table )) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  (TurtleNextPrefix commands i n ((2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + pos ) ) + (flip + 1 ) ) next_table )
.

Definition solver_entail_wit_10_1 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos < W)) (PreH19 : (0 <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH22 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH23 : (dp <> 0)) (PreH24 : (ndp <> 0)) (PreH25 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (TurtleLayerMeaning commands i changes current_table )) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= (pos + 1 )) ”
  &&  “ ((pos + 1 ) <= W) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (0 <= ((((c * 2 ) + dir ) * W ) + (pos + 1 ) )) ”
  &&  “ (((((c * 2 ) + dir ) * W ) + (pos + 1 ) ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + (pos + 1 ) ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos < W)) (PreH19 : (0 <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH22 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH23 : (dp <> 0)) (PreH24 : (ndp <> 0)) (PreH25 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (TurtleLayerMeaning commands i changes current_table )) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) ) next_table ) ”
  &&  “ (((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) <= (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_10_1_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos < W)) (PreH19 : (0 <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH22 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH23 : (dp <> 0)) (PreH24 : (ndp <> 0)) (PreH25 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (TurtleLayerMeaning commands i changes current_table )) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  (TurtleNextPrefix commands i n (2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) ) next_table )
.

Definition solver_entail_wit_10_1_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (flip > 1)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos < W)) (PreH19 : (0 <= flip)) (PreH20 : (flip <= 2)) (PreH21 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH22 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH23 : (dp <> 0)) (PreH24 : (ndp <> 0)) (PreH25 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (TurtleLayerMeaning commands i changes current_table )) (PreH28 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  (((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) <= (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_10_2 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) = 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= (pos + 1 )) ”
  &&  “ ((pos + 1 ) <= W) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (0 <= ((((c * 2 ) + dir ) * W ) + (pos + 1 ) )) ”
  &&  “ (((((c * 2 ) + dir ) * W ) + (pos + 1 ) ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + (pos + 1 ) ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) = 0)),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_10_2_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )) (PreH36 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) = 0)),
  (TurtleNextPrefix commands i n (2 * ((((c * 2 ) + dir ) * ((2 * len ) + 1 ) ) + (pos + 1 ) ) ) next_table )
.

Definition solver_entail_wit_11 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH20 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH21 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands i changes current_table )) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= (dir + 1 )) ”
  &&  “ ((dir + 1 ) <= 2) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + (dir + 1 ) ) * W ) ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH20 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH21 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands i changes current_table )) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n (2 * (((c * 2 ) + (dir + 1 ) ) * ((2 * len ) + 1 ) ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (pos >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir < 2)) (PreH17 : (0 <= pos)) (PreH18 : (pos <= W)) (PreH19 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH20 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH21 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands i changes current_table )) (PreH27 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  (TurtleNextPrefix commands i n (2 * (((c * 2 ) + (dir + 1 ) ) * ((2 * len ) + 1 ) ) ) next_table )
.

Definition solver_entail_wit_12 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (changes + 1 )) ”
  &&  “ (0 <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((4 * (c + 1 ) ) * W ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((4 * (c + 1 ) ) * ((2 * len ) + 1 ) ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_12_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (dp: Z) (ndp: Z)  (PreH1 : (dir >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= changes)) (PreH15 : (0 <= dir)) (PreH16 : (dir <= 2)) (PreH17 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands i changes current_table )) (PreH23 : (TurtleNextPrefix commands i changes (2 * (((c * 2 ) + dir ) * W ) ) next_table )),
  (TurtleNextPrefix commands i n ((4 * (c + 1 ) ) * ((2 * len ) + 1 ) ) next_table )
.

Definition solver_entail_wit_13 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dp: Z) (ndp: Z)  (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= (changes + 1 ))) (PreH15 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH16 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands i changes current_table )) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c ) * W ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (next_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table_2 ) ”
  &&  “ (TurtleNextPrefix commands i changes ((((changes + 1 ) * 2 ) * W ) * 2 ) next_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dp: Z) (ndp: Z)  (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= (changes + 1 ))) (PreH15 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH16 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands i changes current_table )) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c ) * W ) next_table )),
  TT && emp 
|--
  “ (TurtleNextPrefix commands i n ((((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ) * 2 ) next_table ) ”
  &&  emp
).

Definition solver_entail_wit_13_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dp: Z) (ndp: Z)  (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i < len)) (PreH13 : (0 <= c)) (PreH14 : (c <= (changes + 1 ))) (PreH15 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH16 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH17 : (dp <> 0)) (PreH18 : (ndp <> 0)) (PreH19 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (TurtleLayerMeaning commands i changes current_table )) (PreH22 : (TurtleNextPrefix commands i changes ((4 * c ) * W ) next_table )),
  (TurtleNextPrefix commands i n ((((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ) * 2 ) next_table )
.

Definition solver_entail_wit_14 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= i)) (PreH11 : (i < len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (TurtleLayerMeaning commands i changes current_table )) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1 ) * 2 ) * W ) * 2 ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  EX (current_table_2: (@list Z))  (spare_table: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= len) ”
  &&  “ (0 <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (ndp <> 0) ”
  &&  “ (dp <> 0) ”
  &&  “ (((@Zlength Z) (current_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands (i + 1 ) changes current_table_2 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) current_table_2 )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) spare_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= i)) (PreH11 : (i < len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (TurtleLayerMeaning commands i changes current_table )) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1 ) * 2 ) * W ) * 2 ) next_table )),
  TT && emp 
|--
  “ (TurtleLayerMeaning commands (i + 1 ) n next_table ) ”
  &&  emp
).

Definition solver_entail_wit_14_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= i)) (PreH11 : (i < len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (TurtleLayerMeaning commands i changes current_table )) (PreH17 : (TurtleNextPrefix commands i changes ((((changes + 1 ) * 2 ) * W ) * 2 ) next_table )),
  (TurtleLayerMeaning commands (i + 1 ) n next_table )
.

Definition solver_entail_wit_15 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i >= len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i >= len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  TT && emp 
|--
  “ (TurtleLayerMeaning commands len n current_table ) ”
  &&  emp
).

Definition solver_entail_wit_15_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i >= len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  (TurtleLayerMeaning commands len n current_table )
.

Definition solver_entail_wit_16 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (dp <> 0)) (PreH11 : (ndp <> 0)) (PreH12 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH13 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH14 : (TurtleLayerMeaning commands len changes final_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (changes + 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((0 * 2 ) * W ) 0 ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (dp <> 0)) (PreH11 : (ndp <> 0)) (PreH12 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH13 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH14 : (TurtleLayerMeaning commands len changes final_table )),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((0 * 2 ) * ((2 * len ) + 1 ) ) 0 ) ”
  &&  emp
).

Definition solver_entail_wit_16_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (dp <> 0)) (PreH11 : (ndp <> 0)) (PreH12 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH13 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH14 : (TurtleLayerMeaning commands len changes final_table )),
  (TurtleAnswerPrefix commands n ((0 * 2 ) * ((2 * len ) + 1 ) ) 0 )
.

Definition solver_entail_wit_17 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) = 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes (((c * 2 ) + 0 ) * W ) ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) = 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) ans ) ”
  &&  emp
).

Definition solver_entail_wit_17_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) = 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  (TurtleAnswerPrefix commands n (((c * 2 ) + 0 ) * ((2 * len ) + 1 ) ) ans )
.

Definition solver_entail_wit_18 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + 0 )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + 0 ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + 0 ) ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + 0 ) ans ) ”
  &&  “ (((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + 0 ) <= (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_18_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + 0 ) ans )
.

Definition solver_entail_wit_18_split_goal_2 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d < 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  (((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + 0 ) <= (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_19 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (p < W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d < 2)) (PreH15 : (0 <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c ) 1) = 0)) (PreH18 : (0 <= ans)) (PreH19 : (ans <= len)) (PreH20 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH21 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands len changes final_table )) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= ((((c * 2 ) + d ) * W ) + p )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (p < W) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + p )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans ) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "W" ) )) # Int  |-> W)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "changes" ) )) # Int  |-> changes)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "O" ) )) # Int  |-> O)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "ndp" ) )) # Ptr  |-> ndp)
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (ans <= INT_MAX)) (PreH2 : (p <= INT_MAX)) (PreH3 : (d <= INT_MAX)) (PreH4 : (c <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (d >= INT_MIN)) (PreH12 : (c >= INT_MIN)) (PreH13 : (O >= INT_MIN)) (PreH14 : (W >= INT_MIN)) (PreH15 : (len >= INT_MIN)) (PreH16 : (changes >= INT_MIN)) (PreH17 : (p < W)) (PreH18 : (changes = n)) (PreH19 : (len = ((@Zlength Z) (commands)))) (PreH20 : (W = ((2 * len ) + 1 ))) (PreH21 : (O = len)) (PreH22 : (1 <= len)) (PreH23 : (len <= 100)) (PreH24 : (1 <= changes)) (PreH25 : (changes <= 50)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH27 : (0 <= c)) (PreH28 : (c <= changes)) (PreH29 : (0 <= d)) (PreH30 : (d < 2)) (PreH31 : (0 <= p)) (PreH32 : (p <= W)) (PreH33 : ((Z.land (changes - c ) 1) = 0)) (PreH34 : (0 <= ans)) (PreH35 : (ans <= len)) (PreH36 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH37 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH38 : (dp <> 0)) (PreH39 : (ndp <> 0)) (PreH40 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH41 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH42 : (TurtleLayerMeaning commands len changes final_table )) (PreH43 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  TT && emp 
|--
  “ (((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + p ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) )) ”
  &&  emp
).

Definition solver_entail_wit_19_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (ans <= INT_MAX)) (PreH2 : (p <= INT_MAX)) (PreH3 : (d <= INT_MAX)) (PreH4 : (c <= INT_MAX)) (PreH5 : (O <= INT_MAX)) (PreH6 : (W <= INT_MAX)) (PreH7 : (len <= INT_MAX)) (PreH8 : (changes <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (d >= INT_MIN)) (PreH12 : (c >= INT_MIN)) (PreH13 : (O >= INT_MIN)) (PreH14 : (W >= INT_MIN)) (PreH15 : (len >= INT_MIN)) (PreH16 : (changes >= INT_MIN)) (PreH17 : (p < W)) (PreH18 : (changes = n)) (PreH19 : (len = ((@Zlength Z) (commands)))) (PreH20 : (W = ((2 * len ) + 1 ))) (PreH21 : (O = len)) (PreH22 : (1 <= len)) (PreH23 : (len <= 100)) (PreH24 : (1 <= changes)) (PreH25 : (changes <= 50)) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH27 : (0 <= c)) (PreH28 : (c <= changes)) (PreH29 : (0 <= d)) (PreH30 : (d < 2)) (PreH31 : (0 <= p)) (PreH32 : (p <= W)) (PreH33 : ((Z.land (changes - c ) 1) = 0)) (PreH34 : (0 <= ans)) (PreH35 : (ans <= len)) (PreH36 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH37 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH38 : (dp <> 0)) (PreH39 : (ndp <> 0)) (PreH40 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH41 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH42 : (TurtleLayerMeaning commands len changes final_table )) (PreH43 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  (((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + p ) < (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ))
.

Definition solver_entail_wit_20_1 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + (p + 1 ) )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + (p + 1 ) ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + (p + 1 ) ) retval ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) (p - len ) ) ”
  &&  emp
).

Definition solver_entail_wit_20_1_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) (p - len ) )
.

Definition solver_entail_wit_20_2 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + (p + 1 ) )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + (p + 1 ) ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + (p + 1 ) ) retval ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) (-(p - len )) ) ”
  &&  emp
).

Definition solver_entail_wit_20_2_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval > ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) (-(p - len )) )
.

Definition solver_entail_wit_20_3 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + (p + 1 ) )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + (p + 1 ) ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + (p + 1 ) ) ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) ans ) ”
  &&  emp
).

Definition solver_entail_wit_20_3_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : (0 <= (p - O ))) (PreH3 : (retval = (p - O ))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) ans )
.

Definition solver_entail_wit_20_4 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + (p + 1 ) )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + (p + 1 ) ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + (p + 1 ) ) ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) ans ) ”
  &&  emp
).

Definition solver_entail_wit_20_4_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z) (retval: Z)  (PreH1 : (retval <= ans)) (PreH2 : ((p - O ) < 0)) (PreH3 : (retval = (-(p - O )))) (PreH4 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH5 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH6 : (ans <= INT_MAX)) (PreH7 : (O <= INT_MAX)) (PreH8 : (len <= INT_MAX)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (O >= INT_MIN)) (PreH11 : (len >= INT_MIN)) (PreH12 : (p < W)) (PreH13 : (changes = n)) (PreH14 : (len = ((@Zlength Z) (commands)))) (PreH15 : (W = ((2 * len ) + 1 ))) (PreH16 : (O = len)) (PreH17 : (1 <= len)) (PreH18 : (len <= 100)) (PreH19 : (1 <= changes)) (PreH20 : (changes <= 50)) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH22 : (0 <= c)) (PreH23 : (c <= changes)) (PreH24 : (0 <= d)) (PreH25 : (d < 2)) (PreH26 : (0 <= p)) (PreH27 : (p <= W)) (PreH28 : ((Z.land (changes - c ) 1) = 0)) (PreH29 : (0 <= ans)) (PreH30 : (ans <= len)) (PreH31 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH32 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH33 : (dp <> 0)) (PreH34 : (ndp <> 0)) (PreH35 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH36 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH37 : (TurtleLayerMeaning commands len changes final_table )) (PreH38 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH39 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) ans )
.

Definition solver_entail_wit_20_5 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH36 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) = 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + (p + 1 ) )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + (p + 1 ) ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + (p + 1 ) ) ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH36 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) = 0)),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) ans ) ”
  &&  emp
).

Definition solver_entail_wit_20_5_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH36 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) = 0)),
  (TurtleAnswerPrefix commands n ((((c * 2 ) + d ) * ((2 * len ) + 1 ) ) + (p + 1 ) ) ans )
.

Definition solver_entail_wit_21 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d < 2)) (PreH15 : (0 <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c ) 1) = 0)) (PreH18 : (0 <= ans)) (PreH19 : (ans <= len)) (PreH20 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH21 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands len changes final_table )) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 2) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes (((c * 2 ) + (d + 1 ) ) * W ) ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d < 2)) (PreH15 : (0 <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c ) 1) = 0)) (PreH18 : (0 <= ans)) (PreH19 : (ans <= len)) (PreH20 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH21 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands len changes final_table )) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((c * 2 ) + (d + 1 ) ) * ((2 * len ) + 1 ) ) ans ) ”
  &&  emp
).

Definition solver_entail_wit_21_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (p >= W)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d < 2)) (PreH15 : (0 <= p)) (PreH16 : (p <= W)) (PreH17 : ((Z.land (changes - c ) 1) = 0)) (PreH18 : (0 <= ans)) (PreH19 : (ans <= len)) (PreH20 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH21 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH22 : (dp <> 0)) (PreH23 : (ndp <> 0)) (PreH24 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH25 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH26 : (TurtleLayerMeaning commands len changes final_table )) (PreH27 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  (TurtleAnswerPrefix commands n (((c * 2 ) + (d + 1 ) ) * ((2 * len ) + 1 ) ) ans )
.

Definition solver_entail_wit_22_1 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (changes + 1 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes (((c + 1 ) * 2 ) * W ) ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((c + 1 ) * 2 ) * ((2 * len ) + 1 ) ) ans ) ”
  &&  emp
).

Definition solver_entail_wit_22_1_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (d >= 2)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= changes)) (PreH13 : (0 <= d)) (PreH14 : (d <= 2)) (PreH15 : ((Z.land (changes - c ) 1) = 0)) (PreH16 : (0 <= ans)) (PreH17 : (ans <= len)) (PreH18 : (dp <> 0)) (PreH19 : (ndp <> 0)) (PreH20 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH21 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH22 : (TurtleLayerMeaning commands len changes final_table )) (PreH23 : (TurtleAnswerPrefix commands changes (((c * 2 ) + d ) * W ) ans )),
  (TurtleAnswerPrefix commands n (((c + 1 ) * 2 ) * ((2 * len ) + 1 ) ) ans )
.

Definition solver_entail_wit_22_2 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) <> 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= (c + 1 )) ”
  &&  “ ((c + 1 ) <= (changes + 1 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table_2 ) ”
  &&  “ (TurtleAnswerPrefix commands changes (((c + 1 ) * 2 ) * W ) ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) <> 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  TT && emp 
|--
  “ (TurtleAnswerPrefix commands n (((c + 1 ) * 2 ) * ((2 * len ) + 1 ) ) ans ) ”
  &&  emp
).

Definition solver_entail_wit_22_2_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : ((Z.land (changes - c ) 1) <> 0)) (PreH2 : (c <= changes)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= c)) (PreH13 : (c <= (changes + 1 ))) (PreH14 : (0 <= ans)) (PreH15 : (ans <= len)) (PreH16 : (dp <> 0)) (PreH17 : (ndp <> 0)) (PreH18 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH20 : (TurtleLayerMeaning commands len changes final_table )) (PreH21 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  (TurtleAnswerPrefix commands n (((c + 1 ) * 2 ) * ((2 * len ) + 1 ) ) ans )
.

Definition solver_entail_wit_23 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= (changes + 1 ))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands len changes final_table )) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  EX (final_table_2: (@list Z))  (spare_table_2: (@list Z)) ,
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table_2)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (Spec changes commands ans ) ”
  &&  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table_2 )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table_2 )
) \/
(
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= (changes + 1 ))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands len changes final_table )) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  TT && emp 
|--
  “ (Spec n commands ans ) ”
  &&  emp
).

Definition solver_entail_wit_23_split_goal_1 :=
forall (n: Z) (commands: (@list Z)) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (c > changes)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= c)) (PreH12 : (c <= (changes + 1 ))) (PreH13 : (0 <= ans)) (PreH14 : (ans <= len)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands len changes final_table )) (PreH20 : (TurtleAnswerPrefix commands changes ((c * 2 ) * W ) ans )),
  (Spec n commands ans )
.

Definition solver_return_wit_1 :=
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (Spec changes commands ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (Spec n commands ans ) ”
  &&  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
) \/
(
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (Spec changes commands ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
).

Definition solver_return_wit_1_split_goal_spatial :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (Spec changes commands ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
|--
  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_1 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z)  (PreH1 : (1 <= ((@Zlength Z) (commands)))) (PreH2 : (((@Zlength Z) (commands)) <= 100)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH6 : (changes = n)),
  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= ((@Zlength Z) (commands))) ”
  &&  “ (((@Zlength Z) (commands)) < INT_MAX) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84))) ”
  &&  “ (1 <= ((@Zlength Z) (commands))) ”
  &&  “ (((@Zlength Z) (commands)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84))) ”
  &&  “ (changes = n) ”
  &&  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_2 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z)  (PreH1 : (retval = ((@Zlength Z) (commands)))) (PreH2 : (1 <= ((@Zlength Z) (commands)))) (PreH3 : (((@Zlength Z) (commands)) <= 100)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH7 : (changes = n)),
  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  “ ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) = (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  “ (1 = 1) ”
  &&  “ (retval = ((@Zlength Z) (commands))) ”
  &&  “ (1 <= ((@Zlength Z) (commands))) ”
  &&  “ (((@Zlength Z) (commands)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84))) ”
  &&  “ (changes = n) ”
  &&  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_3 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval = ((@Zlength Z) (commands)))) (PreH3 : (1 <= ((@Zlength Z) (commands)))) (PreH4 : (((@Zlength Z) (commands)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH8 : (changes = n)),
  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (0 <= (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  “ ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) <= INT_MAX) ”
  &&  “ ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) = (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) )) ”
  &&  “ (1 = 1) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval = ((@Zlength Z) (commands))) ”
  &&  “ (1 <= ((@Zlength Z) (commands))) ”
  &&  “ (((@Zlength Z) (commands)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84))) ”
  &&  “ (changes = n) ”
  &&  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_4 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval = ((@Zlength Z) (commands)))) (PreH4 : (1 <= ((@Zlength Z) (commands)))) (PreH5 : (((@Zlength Z) (commands)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84)))) (PreH9 : (changes = n)),
  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  (UCharArray.full retval_2 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
|--
  “ (retval_3 <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (retval = ((@Zlength Z) (commands))) ”
  &&  “ (1 <= ((@Zlength Z) (commands))) ”
  &&  “ (((@Zlength Z) (commands)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (commands)))) -> (((Znth i commands 0) = 70) \/ ((Znth i commands 0) = 84))) ”
  &&  “ (changes = n) ”
  &&  (((retval_2 + (((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval ) * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i retval_2 ((((0 * 2 ) + 0 ) * ((2 * retval ) + 1 ) ) + retval ) 0 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  (UCharArray.full retval_3 (((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ) ((@repeat_Z Z) (0) ((((changes + 1 ) * 2 ) * ((2 * retval ) + 1 ) ))) )
  **  (CharArray.full s (((@Zlength Z) (commands)) + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
.

Definition solver_partial_solve_wit_5 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (dp: Z) (ndp: Z)  (PreH1 : (i < len)) (PreH2 : (changes = n)) (PreH3 : (len = ((@Zlength Z) (commands)))) (PreH4 : (W = ((2 * len ) + 1 ))) (PreH5 : (O = len)) (PreH6 : (1 <= len)) (PreH7 : (len <= 100)) (PreH8 : (1 <= changes)) (PreH9 : (changes <= 50)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= (((changes + 1 ) * 2 ) * W ))) (PreH14 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH15 : (dp <> 0)) (PreH16 : (ndp <> 0)) (PreH17 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH18 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH19 : (TurtleLayerMeaning commands i changes current_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (0 = 0) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (i < len) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= len) ”
  &&  “ (0 <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
.

Definition solver_partial_solve_wit_6 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH2 : (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (i <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (pos < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= i)) (PreH20 : (i < len)) (PreH21 : (0 <= c)) (PreH22 : (c <= changes)) (PreH23 : (0 <= dir)) (PreH24 : (dir < 2)) (PreH25 : (0 <= pos)) (PreH26 : (pos <= W)) (PreH27 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH28 : (0 <= ((((c * 2 ) + dir ) * W ) + pos ))) (PreH29 : (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands i changes current_table )) (PreH35 : (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= ((((c * 2 ) + dir ) * W ) + pos )) ”
  &&  “ (((((c * 2 ) + dir ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (pos < W) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos <= W) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (0 <= ((((c * 2 ) + dir ) * W ) + pos )) ”
  &&  “ (((((c * 2 ) + dir ) * W ) + pos ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes (2 * ((((c * 2 ) + dir ) * W ) + pos ) ) next_table ) ”
  &&  (((dp + (((((c * 2 ) + dir ) * W ) + pos ) * sizeof(UCHAR)))) # UChar  |-> (Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0))
  **  (UCharArray.missing_i dp ((((c * 2 ) + dir ) * W ) + pos ) 0 (((changes + 1 ) * 2 ) * W ) current_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
.

Definition solver_partial_solve_wit_7 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : ((c + flip ) <= changes)) (PreH2 : (flip <= 1)) (PreH3 : (changes = n)) (PreH4 : (len = ((@Zlength Z) (commands)))) (PreH5 : (W = ((2 * len ) + 1 ))) (PreH6 : (O = len)) (PreH7 : (1 <= len)) (PreH8 : (len <= 100)) (PreH9 : (1 <= changes)) (PreH10 : (changes <= 50)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH12 : (0 <= i)) (PreH13 : (i < len)) (PreH14 : (0 <= c)) (PreH15 : (c <= changes)) (PreH16 : (0 <= dir)) (PreH17 : (dir < 2)) (PreH18 : (0 <= pos)) (PreH19 : (pos < W)) (PreH20 : (0 <= flip)) (PreH21 : (flip <= 2)) (PreH22 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH23 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH24 : (dp <> 0)) (PreH25 : (ndp <> 0)) (PreH26 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH27 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH28 : (TurtleLayerMeaning commands i changes current_table )) (PreH29 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char  |-> (Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s i 0 (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
.

Definition solver_partial_solve_wit_8 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) ”
  &&  “ ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (pos < W) ”
  &&  “ (pos >= 0) ”
  &&  “ (0 <= (Z.lxor dir 1)) ”
  &&  “ ((Z.lxor dir 1) < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  (((ndp + ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ndp (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) 0 (((changes + 1 ) * 2 ) * W ) next_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
.

Definition solver_partial_solve_wit_9 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ))) (PreH2 : ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (pos < W)) (PreH4 : (pos >= 0)) (PreH5 : (0 <= (Z.lxor dir 1))) (PreH6 : ((Z.lxor dir 1) < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (dir <= INT_MAX)) (PreH9 : (c <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (O <= INT_MAX)) (PreH12 : (W <= INT_MAX)) (PreH13 : (len <= INT_MAX)) (PreH14 : (changes <= INT_MAX)) (PreH15 : (pos <= INT_MAX)) (PreH16 : (flip >= INT_MIN)) (PreH17 : (dir >= INT_MIN)) (PreH18 : (c >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (O >= INT_MIN)) (PreH21 : (W >= INT_MIN)) (PreH22 : (len >= INT_MIN)) (PreH23 : (changes >= INT_MIN)) (PreH24 : (pos >= INT_MIN)) (PreH25 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH26 : ((c + flip ) <= changes)) (PreH27 : (flip <= 1)) (PreH28 : (changes = n)) (PreH29 : (len = ((@Zlength Z) (commands)))) (PreH30 : (W = ((2 * len ) + 1 ))) (PreH31 : (O = len)) (PreH32 : (1 <= len)) (PreH33 : (len <= 100)) (PreH34 : (1 <= changes)) (PreH35 : (changes <= 50)) (PreH36 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH37 : (0 <= i)) (PreH38 : (i < len)) (PreH39 : (0 <= c)) (PreH40 : (c <= changes)) (PreH41 : (0 <= dir)) (PreH42 : (dir < 2)) (PreH43 : (0 <= pos)) (PreH44 : (pos < W)) (PreH45 : (0 <= flip)) (PreH46 : (flip <= 2)) (PreH47 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH48 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH49 : (dp <> 0)) (PreH50 : (ndp <> 0)) (PreH51 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH52 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH53 : (TurtleLayerMeaning commands i changes current_table )) (PreH54 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH55 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos )) ”
  &&  “ ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (pos < W) ”
  &&  “ (pos >= 0) ”
  &&  “ (0 <= (Z.lxor dir 1)) ”
  &&  “ ((Z.lxor dir 1) < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  (((ndp + ((((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ndp (((((c + flip ) * 2 ) + (Z.lxor dir 1) ) * W ) + pos ) 0 (((changes + 1 ) * 2 ) * W ) next_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
.

Definition solver_partial_solve_wit_10 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) ”
  &&  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((pos + (-1) ) < W) ”
  &&  “ ((pos + (-1) ) >= 0) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + (-1) ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + (-1) ) >= INT_MIN) ”
  &&  “ (dir <> 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  (((ndp + ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ndp (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) 0 (((changes + 1 ) * 2 ) * W ) next_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
.

Definition solver_partial_solve_wit_11 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip <> 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) ”
  &&  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((pos + 1 ) < W) ”
  &&  “ ((pos + 1 ) >= 0) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + 1 ) >= INT_MIN) ”
  &&  “ (dir = 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) = 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip <> 0) ”
  &&  (((ndp + ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ndp (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) 0 (((changes + 1 ) * 2 ) * W ) next_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
.

Definition solver_partial_solve_wit_12 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + (-1) ) < W)) (PreH4 : ((pos + (-1) ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + (-1) ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + (-1) ) >= INT_MIN)) (PreH27 : (dir <> 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) )) ”
  &&  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((pos + (-1) ) < W) ”
  &&  “ ((pos + (-1) ) >= 0) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + (-1) ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + (-1) ) >= INT_MIN) ”
  &&  “ (dir <> 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  (((ndp + ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ndp (((((c + flip ) * 2 ) + dir ) * W ) + (pos + (-1) ) ) 0 (((changes + 1 ) * 2 ) * W ) next_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
.

Definition solver_partial_solve_wit_13 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (current_table: (@list Z)) (next_table: (@list Z)) (len: Z) (W: Z) (O: Z) (i: Z) (c: Z) (dir: Z) (pos: Z) (flip: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ))) (PreH2 : ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : ((pos + 1 ) < W)) (PreH4 : ((pos + 1 ) >= 0)) (PreH5 : (0 <= dir)) (PreH6 : (dir < 2)) (PreH7 : (flip <= INT_MAX)) (PreH8 : (pos <= INT_MAX)) (PreH9 : (dir <= INT_MAX)) (PreH10 : (c <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (O <= INT_MAX)) (PreH13 : (W <= INT_MAX)) (PreH14 : (len <= INT_MAX)) (PreH15 : (changes <= INT_MAX)) (PreH16 : ((pos + 1 ) <= INT_MAX)) (PreH17 : (flip >= INT_MIN)) (PreH18 : (pos >= INT_MIN)) (PreH19 : (dir >= INT_MIN)) (PreH20 : (c >= INT_MIN)) (PreH21 : (i >= INT_MIN)) (PreH22 : (O >= INT_MIN)) (PreH23 : (W >= INT_MIN)) (PreH24 : (len >= INT_MIN)) (PreH25 : (changes >= INT_MIN)) (PreH26 : ((pos + 1 ) >= INT_MIN)) (PreH27 : (dir = 0)) (PreH28 : ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84)) (PreH29 : ((c + flip ) <= changes)) (PreH30 : (flip <= 1)) (PreH31 : (changes = n)) (PreH32 : (len = ((@Zlength Z) (commands)))) (PreH33 : (W = ((2 * len ) + 1 ))) (PreH34 : (O = len)) (PreH35 : (1 <= len)) (PreH36 : (len <= 100)) (PreH37 : (1 <= changes)) (PreH38 : (changes <= 50)) (PreH39 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH40 : (0 <= i)) (PreH41 : (i < len)) (PreH42 : (0 <= c)) (PreH43 : (c <= changes)) (PreH44 : (0 <= dir)) (PreH45 : (dir < 2)) (PreH46 : (0 <= pos)) (PreH47 : (pos < W)) (PreH48 : (0 <= flip)) (PreH49 : (flip <= 2)) (PreH50 : ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0)) (PreH51 : ((((changes + 1 ) * 2 ) * W ) <= INT_MAX)) (PreH52 : (dp <> 0)) (PreH53 : (ndp <> 0)) (PreH54 : (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH55 : (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH56 : (TurtleLayerMeaning commands i changes current_table )) (PreH57 : (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table )) (PreH58 : (flip = 0)),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) next_table )
|--
  “ (0 <= (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) )) ”
  &&  “ ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ ((pos + 1 ) < W) ”
  &&  “ ((pos + 1 ) >= 0) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (flip <= INT_MAX) ”
  &&  “ (pos <= INT_MAX) ”
  &&  “ (dir <= INT_MAX) ”
  &&  “ (c <= INT_MAX) ”
  &&  “ (i <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (W <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (changes <= INT_MAX) ”
  &&  “ ((pos + 1 ) <= INT_MAX) ”
  &&  “ (flip >= INT_MIN) ”
  &&  “ (pos >= INT_MIN) ”
  &&  “ (dir >= INT_MIN) ”
  &&  “ (c >= INT_MIN) ”
  &&  “ (i >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (W >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (changes >= INT_MIN) ”
  &&  “ ((pos + 1 ) >= INT_MIN) ”
  &&  “ (dir = 0) ”
  &&  “ ((Znth i ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) 0) <> 84) ”
  &&  “ ((c + flip ) <= changes) ”
  &&  “ (flip <= 1) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < len) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= dir) ”
  &&  “ (dir < 2) ”
  &&  “ (0 <= pos) ”
  &&  “ (pos < W) ”
  &&  “ (0 <= flip) ”
  &&  “ (flip <= 2) ”
  &&  “ ((Znth ((((c * 2 ) + dir ) * W ) + pos ) current_table 0) <> 0) ”
  &&  “ ((((changes + 1 ) * 2 ) * W ) <= INT_MAX) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (current_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (next_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands i changes current_table ) ”
  &&  “ (TurtleNextPrefix commands i changes ((2 * ((((c * 2 ) + dir ) * W ) + pos ) ) + flip ) next_table ) ”
  &&  “ (flip = 0) ”
  &&  (((ndp + ((((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ndp (((((c + flip ) * 2 ) + dir ) * W ) + (pos + 1 ) ) 0 (((changes + 1 ) * 2 ) * W ) next_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) current_table )
.

Definition solver_partial_solve_wit_14 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (0 <= ((((c * 2 ) + d ) * W ) + p )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (p < W) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + p )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans ) ”
  &&  (((dp + (((((c * 2 ) + d ) * W ) + p ) * sizeof(UCHAR)))) # UChar  |-> (Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0))
  **  (UCharArray.missing_i dp ((((c * 2 ) + d ) * W ) + p ) 0 (((changes + 1 ) * 2 ) * W ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
.

Definition solver_partial_solve_wit_15 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (c: Z) (d: Z) (p: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH2 : (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W ))) (PreH3 : (ans <= INT_MAX)) (PreH4 : (O <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (O >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (p < W)) (PreH10 : (changes = n)) (PreH11 : (len = ((@Zlength Z) (commands)))) (PreH12 : (W = ((2 * len ) + 1 ))) (PreH13 : (O = len)) (PreH14 : (1 <= len)) (PreH15 : (len <= 100)) (PreH16 : (1 <= changes)) (PreH17 : (changes <= 50)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH19 : (0 <= c)) (PreH20 : (c <= changes)) (PreH21 : (0 <= d)) (PreH22 : (d < 2)) (PreH23 : (0 <= p)) (PreH24 : (p <= W)) (PreH25 : ((Z.land (changes - c ) 1) = 0)) (PreH26 : (0 <= ans)) (PreH27 : (ans <= len)) (PreH28 : (0 <= ((((c * 2 ) + d ) * W ) + p ))) (PreH29 : (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W ))) (PreH30 : (dp <> 0)) (PreH31 : (ndp <> 0)) (PreH32 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH33 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH34 : (TurtleLayerMeaning commands len changes final_table )) (PreH35 : (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans )) (PreH36 : ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0)),
  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (INT_MIN < (p - O )) ”
  &&  “ ((p - O ) <= INT_MAX) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + p )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + p ) < (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (O <= INT_MAX) ”
  &&  “ (len <= INT_MAX) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (O >= INT_MIN) ”
  &&  “ (len >= INT_MIN) ”
  &&  “ (p < W) ”
  &&  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= c) ”
  &&  “ (c <= changes) ”
  &&  “ (0 <= d) ”
  &&  “ (d < 2) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= W) ”
  &&  “ ((Z.land (changes - c ) 1) = 0) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (0 <= ((((c * 2 ) + d ) * W ) + p )) ”
  &&  “ (((((c * 2 ) + d ) * W ) + p ) <= (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (TurtleLayerMeaning commands len changes final_table ) ”
  &&  “ (TurtleAnswerPrefix commands changes ((((c * 2 ) + d ) * W ) + p ) ans ) ”
  &&  “ ((Znth ((((c * 2 ) + d ) * W ) + p ) final_table 0) <> 0) ”
  &&  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
.

Definition solver_partial_solve_wit_16 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (Spec changes commands ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full dp (((changes + 1 ) * 2 ) * W ) final_table )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (Spec changes commands ans ) ”
  &&  (UCharArray.full dp (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ) final_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
.

Definition solver_partial_solve_wit_17 :=
forall (n: Z) (commands: (@list Z)) (s: Z) (changes: Z) (final_table: (@list Z)) (spare_table: (@list Z)) (len: Z) (W: Z) (O: Z) (ans: Z) (dp: Z) (ndp: Z)  (PreH1 : (changes = n)) (PreH2 : (len = ((@Zlength Z) (commands)))) (PreH3 : (W = ((2 * len ) + 1 ))) (PreH4 : (O = len)) (PreH5 : (1 <= len)) (PreH6 : (len <= 100)) (PreH7 : (1 <= changes)) (PreH8 : (changes <= 50)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84)))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= len)) (PreH12 : (dp <> 0)) (PreH13 : (ndp <> 0)) (PreH14 : (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH15 : (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W ))) (PreH16 : (Spec changes commands ans )),
  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.full ndp (((changes + 1 ) * 2 ) * W ) spare_table )
|--
  “ (changes = n) ”
  &&  “ (len = ((@Zlength Z) (commands))) ”
  &&  “ (W = ((2 * len ) + 1 )) ”
  &&  “ (O = len) ”
  &&  “ (1 <= len) ”
  &&  “ (len <= 100) ”
  &&  “ (1 <= changes) ”
  &&  “ (changes <= 50) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < len)) -> (((Znth k commands 0) = 70) \/ ((Znth k commands 0) = 84))) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= len) ”
  &&  “ (dp <> 0) ”
  &&  “ (ndp <> 0) ”
  &&  “ (((@Zlength Z) (final_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (((@Zlength Z) (spare_table)) = (((changes + 1 ) * 2 ) * W )) ”
  &&  “ (Spec changes commands ans ) ”
  &&  (UCharArray.full ndp (((n + 1 ) * 2 ) * ((2 * len ) + 1 ) ) spare_table )
  **  (CharArray.full s (len + 1 ) ((@app Z) (commands) (((@cons Z) (0) ((@nil Z))))) )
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
Axiom proof_of_solver_safety_wit_115 : solver_safety_wit_115.
Axiom proof_of_solver_safety_wit_116 : solver_safety_wit_116.
Axiom proof_of_solver_safety_wit_117 : solver_safety_wit_117.
Axiom proof_of_solver_safety_wit_118 : solver_safety_wit_118.
Axiom proof_of_solver_safety_wit_119 : solver_safety_wit_119.
Axiom proof_of_solver_safety_wit_120 : solver_safety_wit_120.
Axiom proof_of_solver_safety_wit_121 : solver_safety_wit_121.
Axiom proof_of_solver_safety_wit_122 : solver_safety_wit_122.
Axiom proof_of_solver_safety_wit_123 : solver_safety_wit_123.
Axiom proof_of_solver_safety_wit_124 : solver_safety_wit_124.
Axiom proof_of_solver_safety_wit_125 : solver_safety_wit_125.
Axiom proof_of_solver_safety_wit_126 : solver_safety_wit_126.
Axiom proof_of_solver_safety_wit_127 : solver_safety_wit_127.
Axiom proof_of_solver_safety_wit_128 : solver_safety_wit_128.
Axiom proof_of_solver_safety_wit_129 : solver_safety_wit_129.
Axiom proof_of_solver_safety_wit_130 : solver_safety_wit_130.
Axiom proof_of_solver_safety_wit_131 : solver_safety_wit_131.
Axiom proof_of_solver_safety_wit_132 : solver_safety_wit_132.
Axiom proof_of_solver_safety_wit_133 : solver_safety_wit_133.
Axiom proof_of_solver_safety_wit_134 : solver_safety_wit_134.
Axiom proof_of_solver_safety_wit_135 : solver_safety_wit_135.
Axiom proof_of_solver_safety_wit_136 : solver_safety_wit_136.
Axiom proof_of_solver_safety_wit_137 : solver_safety_wit_137.
Axiom proof_of_solver_safety_wit_138 : solver_safety_wit_138.
Axiom proof_of_solver_safety_wit_139 : solver_safety_wit_139.
Axiom proof_of_solver_safety_wit_140 : solver_safety_wit_140.
Axiom proof_of_solver_safety_wit_141 : solver_safety_wit_141.
Axiom proof_of_solver_safety_wit_142 : solver_safety_wit_142.
Axiom proof_of_solver_safety_wit_143 : solver_safety_wit_143.
Axiom proof_of_solver_safety_wit_144 : solver_safety_wit_144.
Axiom proof_of_solver_safety_wit_145 : solver_safety_wit_145.
Axiom proof_of_solver_safety_wit_146 : solver_safety_wit_146.
Axiom proof_of_solver_safety_wit_147 : solver_safety_wit_147.
Axiom proof_of_solver_safety_wit_148 : solver_safety_wit_148.
Axiom proof_of_solver_safety_wit_149 : solver_safety_wit_149.
Axiom proof_of_solver_safety_wit_150 : solver_safety_wit_150.
Axiom proof_of_solver_safety_wit_151 : solver_safety_wit_151.
Axiom proof_of_solver_safety_wit_152 : solver_safety_wit_152.
Axiom proof_of_solver_safety_wit_153 : solver_safety_wit_153.
Axiom proof_of_solver_safety_wit_154 : solver_safety_wit_154.
Axiom proof_of_solver_safety_wit_155 : solver_safety_wit_155.
Axiom proof_of_solver_safety_wit_156 : solver_safety_wit_156.
Axiom proof_of_solver_safety_wit_157 : solver_safety_wit_157.
Axiom proof_of_solver_safety_wit_158 : solver_safety_wit_158.
Axiom proof_of_solver_safety_wit_159 : solver_safety_wit_159.
Axiom proof_of_solver_safety_wit_160 : solver_safety_wit_160.
Axiom proof_of_solver_safety_wit_161 : solver_safety_wit_161.
Axiom proof_of_solver_safety_wit_162 : solver_safety_wit_162.
Axiom proof_of_solver_safety_wit_163 : solver_safety_wit_163.
Axiom proof_of_solver_safety_wit_164 : solver_safety_wit_164.
Axiom proof_of_solver_safety_wit_165 : solver_safety_wit_165.
Axiom proof_of_solver_safety_wit_166 : solver_safety_wit_166.
Axiom proof_of_solver_safety_wit_167 : solver_safety_wit_167.
Axiom proof_of_solver_safety_wit_168 : solver_safety_wit_168.
Axiom proof_of_solver_safety_wit_169 : solver_safety_wit_169.
Axiom proof_of_solver_safety_wit_170 : solver_safety_wit_170.
Axiom proof_of_solver_safety_wit_171 : solver_safety_wit_171.
Axiom proof_of_solver_safety_wit_172 : solver_safety_wit_172.
Axiom proof_of_solver_safety_wit_173 : solver_safety_wit_173.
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
Axiom proof_of_solver_entail_wit_7_6 : solver_entail_wit_7_6.
Axiom proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Axiom proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Axiom proof_of_solver_entail_wit_8_3 : solver_entail_wit_8_3.
Axiom proof_of_solver_entail_wit_8_4 : solver_entail_wit_8_4.
Axiom proof_of_solver_entail_wit_8_5 : solver_entail_wit_8_5.
Axiom proof_of_solver_entail_wit_8_6 : solver_entail_wit_8_6.
Axiom proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Axiom proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Axiom proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3.
Axiom proof_of_solver_entail_wit_9_4 : solver_entail_wit_9_4.
Axiom proof_of_solver_entail_wit_9_5 : solver_entail_wit_9_5.
Axiom proof_of_solver_entail_wit_9_6 : solver_entail_wit_9_6.
Axiom proof_of_solver_entail_wit_9_7 : solver_entail_wit_9_7.
Axiom proof_of_solver_entail_wit_9_8 : solver_entail_wit_9_8.
Axiom proof_of_solver_entail_wit_9_9 : solver_entail_wit_9_9.
Axiom proof_of_solver_entail_wit_9_10 : solver_entail_wit_9_10.
Axiom proof_of_solver_entail_wit_9_11 : solver_entail_wit_9_11.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_entail_wit_14 : solver_entail_wit_14.
Axiom proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Axiom proof_of_solver_entail_wit_16 : solver_entail_wit_16.
Axiom proof_of_solver_entail_wit_17 : solver_entail_wit_17.
Axiom proof_of_solver_entail_wit_18 : solver_entail_wit_18.
Axiom proof_of_solver_entail_wit_19 : solver_entail_wit_19.
Axiom proof_of_solver_entail_wit_20_1 : solver_entail_wit_20_1.
Axiom proof_of_solver_entail_wit_20_2 : solver_entail_wit_20_2.
Axiom proof_of_solver_entail_wit_20_3 : solver_entail_wit_20_3.
Axiom proof_of_solver_entail_wit_20_4 : solver_entail_wit_20_4.
Axiom proof_of_solver_entail_wit_20_5 : solver_entail_wit_20_5.
Axiom proof_of_solver_entail_wit_21 : solver_entail_wit_21.
Axiom proof_of_solver_entail_wit_22_1 : solver_entail_wit_22_1.
Axiom proof_of_solver_entail_wit_22_2 : solver_entail_wit_22_2.
Axiom proof_of_solver_entail_wit_23 : solver_entail_wit_23.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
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

End VC_Correct.
