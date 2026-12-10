From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P010_48A_rock_paper_scissors_lib.
Local Open Scope sac.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i8.[16]], i8)%ctype :=
  fun F =>
ALL (players: (@list (@list Z))),
ALL (game_mem: (@list (@list (@option Z)))),
HoareFun ([ * i8.[16]], i8)%ctype
  (fun g =>
  (“ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )))
  (fun g retval =>
  (EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (retval = (Znth 0 result 0)) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )))
  F.
End solver.
Module beats.
Definition default : naive_C_Rules.Spec ([ * i8.[16]; i32; i32], i32)%ctype :=
  fun F =>
ALL (players: (@list (@list Z))),
ALL (game_mem: (@list (@list (@option Z)))),
HoareFun ([ * i8.[16]; i32; i32], i32)%ctype
  (fun '((_ as g), ((_ as ia), (_ as ib))) =>
  (“ (0 <= ia) ”
  &&  “ (ia < 3) ”
  &&  “ (0 <= ib) ”
  &&  “ (ib < 3) ”
  &&  “ (ia <> ib) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )))
  (fun '((_ as g), ((_ as ia), (_ as ib))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )))
  F.
End beats.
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
Module beats.
Definition default : Assertion :=
  func_ptr_spec ( &( "beats" ) ) Specs.beats.default.
End beats.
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

(*----- Function beats -----*)

Definition beats_safety_wit_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  (PreH1 : (0 <= ia)) (PreH2 : (ia < 3)) (PreH3 : (0 <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia <> ib)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "ac" ) )) # Char  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition beats_safety_wit_2 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= ia)) (PreH2 : (ia < 3)) (PreH3 : (0 <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia <> ib)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "bc" ) )) # Char  |->_)
  **  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) )
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition beats_safety_wit_3 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= ia)) (PreH2 : (ia < 3)) (PreH3 : (0 <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia <> ib)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (114 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 114) ”
.

Definition beats_safety_wit_4 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH2 : (0 <= ia)) (PreH3 : (ia < 3)) (PreH4 : (0 <= ib)) (PreH5 : (ib < 3)) (PreH6 : (ia <> ib)) (PreH7 : (((@Zlength (@list Z)) (players)) = 3)) (PreH8 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH9 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (115 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 115) ”
.

Definition beats_safety_wit_5 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 115)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH3 : (0 <= ia)) (PreH4 : (ia < 3)) (PreH5 : (0 <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia <> ib)) (PreH8 : (((@Zlength (@list Z)) (players)) = 3)) (PreH9 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH10 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (115 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 115) ”
.

Definition beats_safety_wit_6 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH2 : (0 <= ia)) (PreH3 : (ia < 3)) (PreH4 : (0 <= ib)) (PreH5 : (ib < 3)) (PreH6 : (ia <> ib)) (PreH7 : (((@Zlength (@list Z)) (players)) = 3)) (PreH8 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH9 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH10 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (115 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 115) ”
.

Definition beats_safety_wit_7 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH2 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ False ”
.

Definition beats_safety_wit_8 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH3 : (0 <= ia)) (PreH4 : (ia < 3)) (PreH5 : (0 <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia <> ib)) (PreH8 : (((@Zlength (@list Z)) (players)) = 3)) (PreH9 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH10 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (112 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 112) ”
.

Definition beats_safety_wit_9 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH3 : (0 <= ia)) (PreH4 : (ia < 3)) (PreH5 : (0 <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia <> ib)) (PreH8 : (((@Zlength (@list Z)) (players)) = 3)) (PreH9 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH10 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (112 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 112) ”
.

Definition beats_safety_wit_10 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH2 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (112 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 112) ”
.

Definition beats_safety_wit_11 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (112 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 112) ”
.

Definition beats_safety_wit_12 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ False ”
.

Definition beats_safety_wit_13 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH2 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ False ”
.

Definition beats_safety_wit_14 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
  **  ((( &( "bc" ) )) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (114 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 114) ”
.

Definition beats_return_wit_1 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((1 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
).

Definition beats_return_wit_1_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
.

Definition beats_return_wit_1_split_goal_spatial :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition beats_return_wit_2 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 115)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH3 : (0 <= ia)) (PreH4 : (ia < 3)) (PreH5 : (0 <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia <> ib)) (PreH8 : (((@Zlength (@list Z)) (players)) = 3)) (PreH9 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH10 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((1 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 115)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH3 : (0 <= ia)) (PreH4 : (ia < 3)) (PreH5 : (0 <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia <> ib)) (PreH8 : (((@Zlength (@list Z)) (players)) = 3)) (PreH9 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH10 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
).

Definition beats_return_wit_2_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 115)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH3 : (0 <= ia)) (PreH4 : (ia < 3)) (PreH5 : (0 <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia <> ib)) (PreH8 : (((@Zlength (@list Z)) (players)) = 3)) (PreH9 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH10 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
.

Definition beats_return_wit_2_split_goal_spatial :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 115)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH3 : (0 <= ia)) (PreH4 : (ia < 3)) (PreH5 : (0 <= ib)) (PreH6 : (ib < 3)) (PreH7 : (ia <> ib)) (PreH8 : (((@Zlength (@list Z)) (players)) = 3)) (PreH9 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH10 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH11 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition beats_return_wit_3 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 114)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 114)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
).

Definition beats_return_wit_3_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 114)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
.

Definition beats_return_wit_3_split_goal_spatial :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 114)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition beats_return_wit_4 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 114)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((1 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 114)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
).

Definition beats_return_wit_4_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 114)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((1 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
.

Definition beats_return_wit_4_split_goal_spatial :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) = 114)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition beats_return_wit_5 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
).

Definition beats_return_wit_5_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
.

Definition beats_return_wit_5_split_goal_spatial :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH4 : (0 <= ia)) (PreH5 : (ia < 3)) (PreH6 : (0 <= ib)) (PreH7 : (ib < 3)) (PreH8 : (ia <> ib)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition beats_return_wit_6 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
).

Definition beats_return_wit_6_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
.

Definition beats_return_wit_6_split_goal_spatial :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 115)) (PreH3 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition beats_return_wit_7 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 <> 0) -> (Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) )) ”
  &&  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
).

Definition beats_return_wit_7_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  “ ((0 = 0) -> ~((Beats ((@Znth (@list Z)) (ia) (players) ((@nil Z))) ((@Znth (@list Z)) (ib) (players) ((@nil Z))) ))) ”
.

Definition beats_return_wit_7_split_goal_spatial :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 112)) (PreH2 : ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)) <> 112)) (PreH3 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) = 115)) (PreH4 : ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)) <> 114)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ib) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0))))) ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)))) ((Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)))) )
|--
  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition beats_partial_solve_wit_1_pure :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= ia)) (PreH2 : (ia < 3)) (PreH3 : (0 <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia <> ib)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "ac" ) )) # Char  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (Array2.mixed_def (Znth ia game_mem inhabitant) 0 ) ”
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (ib <= INT_MAX)) (PreH2 : (ia <= INT_MAX)) (PreH3 : (ib >= INT_MIN)) (PreH4 : (ia >= INT_MIN)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "ac" ) )) # Char  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (Array2.mixed_def (Znth ia game_mem inhabitant) 0 ) ”
).

Definition beats_partial_solve_wit_1_pure_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (ib <= INT_MAX)) (PreH2 : (ia <= INT_MAX)) (PreH3 : (ib >= INT_MIN)) (PreH4 : (ia >= INT_MIN)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "ac" ) )) # Char  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (Array2.mixed_def (Znth ia game_mem inhabitant) 0 ) ”
.

Definition beats_partial_solve_wit_1_aux :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= ia)) (PreH2 : (ia < 3)) (PreH3 : (0 <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia <> ib)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= ia) ”
  &&  “ (ia < 3) ”
  &&  “ (0 <= ib) ”
  &&  “ (ib < 3) ”
  &&  “ (ia <> ib) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  ((((g + (ia * (16 * sizeof(CHAR)))) + (0 * sizeof(CHAR)))) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  (CharArray.mixed_missing_i (g + (ia * (16 * sizeof(CHAR)))) 0 0 16 (Znth ia game_mem inhabitant) )
  **  (CharArray2.mixed_missing_i g ia 0 3 16 game_mem )
.

Definition beats_partial_solve_wit_1 := beats_partial_solve_wit_1_pure -> beats_partial_solve_wit_1_aux.

Definition beats_partial_solve_wit_2_pure :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= ia)) (PreH2 : (ia < 3)) (PreH3 : (0 <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia <> ib)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "bc" ) )) # Char  |->_)
  **  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) )
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (Array2.mixed_def (Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant) 0 ) ”
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (ib <= INT_MAX)) (PreH2 : (ia <= INT_MAX)) (PreH3 : (ib >= INT_MIN)) (PreH4 : (ia >= INT_MIN)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "bc" ) )) # Char  |->_)
  **  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) )
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (Array2.mixed_def (Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant) 0 ) ”
).

Definition beats_partial_solve_wit_2_pure_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (ib <= INT_MAX)) (PreH2 : (ia <= INT_MAX)) (PreH3 : (ib >= INT_MIN)) (PreH4 : (ia >= INT_MIN)) (PreH5 : (0 <= ia)) (PreH6 : (ia < 3)) (PreH7 : (0 <= ib)) (PreH8 : (ib < 3)) (PreH9 : (ia <> ib)) (PreH10 : (((@Zlength (@list Z)) (players)) = 3)) (PreH11 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH12 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH13 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "bc" ) )) # Char  |->_)
  **  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) )
  **  ((( &( "ac" ) )) # Char  |-> (Array2.mixed_val ((Znth ia game_mem inhabitant)) (0)))
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "ia" ) )) # Int  |-> ia)
  **  ((( &( "ib" ) )) # Int  |-> ib)
|--
  “ (Array2.mixed_def (Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant) 0 ) ”
.

Definition beats_partial_solve_wit_2_aux :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (ia: Z) (ib: Z)  `(Inhabited (@list (@option Z))) (PreH1 : (0 <= ia)) (PreH2 : (ia < 3)) (PreH3 : (0 <= ib)) (PreH4 : (ib < 3)) (PreH5 : (ia <> ib)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) )
|--
  “ (0 <= ia) ”
  &&  “ (ia < 3) ”
  &&  “ (0 <= ib) ”
  &&  “ (ib < 3) ”
  &&  “ (ia <> ib) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  ((((g + (ib * (16 * sizeof(CHAR)))) + (0 * sizeof(CHAR)))) # Char  |-> (Array2.mixed_val ((Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant)) (0)))
  **  (CharArray.mixed_missing_i (g + (ib * (16 * sizeof(CHAR)))) 0 0 16 (Znth ib (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) inhabitant) )
  **  (CharArray2.mixed_missing_i g ib 0 3 16 (Array2.replace_mixed_row (ia) (((@replace_Znth (@option Z)) (0) (((@Some Z) ((Array2.mixed_val ((Znth ia game_mem inhabitant)) (0))))) ((Znth ia game_mem inhabitant)))) (game_mem)) )
.

Definition beats_partial_solve_wit_2 := beats_partial_solve_wit_2_pure -> beats_partial_solve_wit_2_aux.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z)  (PreH1 : (((@Zlength (@list Z)) (players)) = 3)) (PreH2 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH3 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= 3)) (PreH3 : (((@Zlength (@list Z)) (players)) = 3)) (PreH4 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH5 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH6 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_3 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (((i + 1 ) <> (INT_MIN)) \/ (3 <> (-1))) ”
  &&  “ (3 <> 0) ”
.

Definition solver_safety_wit_4 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_7 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i + 2 ) <> (INT_MIN)) \/ (3 <> (-1))) ”
  &&  “ (3 <> 0) ”
.

Definition solver_safety_wit_8 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 2 )) ”
.

Definition solver_safety_wit_9 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_10 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_11 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (retval <> 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH10 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH11 : (i < 3)) (PreH12 : (0 <= i)) (PreH13 : (i <= 3)) (PreH14 : (((@Zlength (@list Z)) (players)) = 3)) (PreH15 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH16 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH17 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= 1)) (PreH5 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH6 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH7 : (retval <> 0)) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH11 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH12 : (i < 3)) (PreH13 : (0 <= i)) (PreH14 : (i <= 3)) (PreH15 : (((@Zlength (@list Z)) (players)) = 3)) (PreH16 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH17 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (70 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 70) ”
.

Definition solver_safety_wit_13 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= 1)) (PreH5 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH6 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH7 : (retval <> 0)) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH11 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH12 : (i < 3)) (PreH13 : (0 <= i)) (PreH14 : (i <= 3)) (PreH15 : (((@Zlength (@list Z)) (players)) = 3)) (PreH16 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH17 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i = 1)) (PreH2 : (i <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH12 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH13 : (i < 3)) (PreH14 : (0 <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (@list Z)) (players)) = 3)) (PreH17 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH18 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (77 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 77) ”
.

Definition solver_safety_wit_15 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i <> 1)) (PreH2 : (i <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH12 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH13 : (i < 3)) (PreH14 : (0 <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (@list Z)) (players)) = 3)) (PreH17 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH18 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (83 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 83) ”
.

Definition solver_safety_wit_16 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (63 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 63) ”
.

Definition solver_safety_wit_17 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (retval <> 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH10 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH11 : (i < 3)) (PreH12 : (0 <= i)) (PreH13 : (i <= 3)) (PreH14 : (((@Zlength (@list Z)) (players)) = 3)) (PreH15 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH16 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH17 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_20 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (retval <> 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH10 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH11 : (i < 3)) (PreH12 : (0 <= i)) (PreH13 : (i <= 3)) (PreH14 : (((@Zlength (@list Z)) (players)) = 3)) (PreH15 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH16 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH17 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z)  (PreH1 : (((@Zlength (@list Z)) (players)) = 3)) (PreH2 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH3 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 3) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z))))  (PreH1 : (((@Zlength (@list Z)) (players)) = 3)) (PreH2 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH3 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z))))  (PreH1 : (((@Zlength (@list Z)) (players)) = 3)) (PreH2 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH3 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (j) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (j) (((@Znth (@list Z)) (i) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (i) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (i) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))
.

Definition solver_entail_wit_2_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 3) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition solver_entail_wit_2_2 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = 0)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (retval <> 0)) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH10 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH11 : (i < 3)) (PreH12 : (0 <= i)) (PreH13 : (i <= 3)) (PreH14 : (((@Zlength (@list Z)) (players)) = 3)) (PreH15 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH16 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH17 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 3) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition solver_return_wit_1 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (63 = (Znth 0 result 0)) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (i: Z)  (PreH1 : (i >= 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  TT && emp 
|--
  EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (63 = (Znth 0 result 0)) ”
  &&  emp
).

Definition solver_return_wit_2 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= 1)) (PreH5 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH6 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH7 : (retval <> 0)) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH11 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH12 : (i < 3)) (PreH13 : (0 <= i)) (PreH14 : (i <= 3)) (PreH15 : (((@Zlength (@list Z)) (players)) = 3)) (PreH16 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH17 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (70 = (Znth 0 result 0)) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= 1)) (PreH5 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH6 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH7 : (retval <> 0)) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH11 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH12 : (i < 3)) (PreH13 : (0 <= i)) (PreH14 : (i <= 3)) (PreH15 : (((@Zlength (@list Z)) (players)) = 3)) (PreH16 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH17 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH18 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  TT && emp 
|--
  EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (70 = (Znth 0 result 0)) ”
  &&  emp
).

Definition solver_return_wit_3 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i = 1)) (PreH2 : (i <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH12 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH13 : (i < 3)) (PreH14 : (0 <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (@list Z)) (players)) = 3)) (PreH17 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH18 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (77 = (Znth 0 result 0)) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i = 1)) (PreH2 : (i <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH12 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH13 : (i < 3)) (PreH14 : (0 <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (@list Z)) (players)) = 3)) (PreH17 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH18 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  TT && emp 
|--
  EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (77 = (Znth 0 result 0)) ”
  &&  emp
).

Definition solver_return_wit_4 :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i <> 1)) (PreH2 : (i <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH12 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH13 : (i < 3)) (PreH14 : (0 <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (@list Z)) (players)) = 3)) (PreH17 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH18 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (83 = (Znth 0 result 0)) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (i: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i <> 1)) (PreH2 : (i <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : ((retval_2 <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval_2 = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (retval <> 0)) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH12 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH13 : (i < 3)) (PreH14 : (0 <= i)) (PreH15 : (i <= 3)) (PreH16 : (((@Zlength (@list Z)) (players)) = 3)) (PreH17 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH18 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH19 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  TT && emp 
|--
  EX (result: (@list Z)) ,
  “ (Spec ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) result ) ”
  &&  “ (83 = (Znth 0 result 0)) ”
  &&  emp
).

Definition solver_partial_solve_wit_1_pure :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (i <> ((i + 1 ) % ( 3 ) )) ”
  &&  “ (((i + 1 ) % ( 3 ) ) < 3) ”
  &&  “ (0 <= ((i + 1 ) % ( 3 ) )) ”
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (i < 3)) (PreH4 : (0 <= i)) (PreH5 : (i <= 3)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= ((i + 1 ) % ( 3 ) )) ”
  &&  “ (((i + 1 ) % ( 3 ) ) < 3) ”
  &&  “ (i <> ((i + 1 ) % ( 3 ) )) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
).

Definition solver_partial_solve_wit_1_pure_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (i < 3)) (PreH4 : (0 <= i)) (PreH5 : (i <= 3)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= ((i + 1 ) % ( 3 ) )) ”
.

Definition solver_partial_solve_wit_1_pure_split_goal_2 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (i < 3)) (PreH4 : (0 <= i)) (PreH5 : (i <= 3)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (((i + 1 ) % ( 3 ) ) < 3) ”
.

Definition solver_partial_solve_wit_1_pure_split_goal_3 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (i < 3)) (PreH4 : (0 <= i)) (PreH5 : (i <= 3)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (i <> ((i + 1 ) % ( 3 ) )) ”
.

Definition solver_partial_solve_wit_1_pure_split_goal_4 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (i < 3)) (PreH4 : (0 <= i)) (PreH5 : (i <= 3)) (PreH6 : (((@Zlength (@list Z)) (players)) = 3)) (PreH7 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH8 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH9 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
.

Definition solver_partial_solve_wit_1_aux :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z)  (PreH1 : (i < 3)) (PreH2 : (0 <= i)) (PreH3 : (i <= 3)) (PreH4 : (((@Zlength (@list Z)) (players)) = 3)) (PreH5 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH6 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH7 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= ((i + 1 ) % ( 3 ) )) ”
  &&  “ (((i + 1 ) % ( 3 ) ) < 3) ”
  &&  “ (i <> ((i + 1 ) % ( 3 ) )) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 3) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition solver_partial_solve_wit_1 := solver_partial_solve_wit_1_pure -> solver_partial_solve_wit_1_aux.

Definition solver_partial_solve_wit_2_pure :=
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (i <> ((i + 2 ) % ( 3 ) )) ”
  &&  “ (((i + 2 ) % ( 3 ) ) < 3) ”
  &&  “ (0 <= ((i + 2 ) % ( 3 ) )) ”
) \/
(
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (i < 3)) (PreH9 : (0 <= i)) (PreH10 : (i <= 3)) (PreH11 : (((@Zlength (@list Z)) (players)) = 3)) (PreH12 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH13 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH14 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= ((i + 2 ) % ( 3 ) )) ”
  &&  “ (((i + 2 ) % ( 3 ) ) < 3) ”
  &&  “ (i <> ((i + 2 ) % ( 3 ) )) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
).

Definition solver_partial_solve_wit_2_pure_split_goal_1 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (i < 3)) (PreH9 : (0 <= i)) (PreH10 : (i <= 3)) (PreH11 : (((@Zlength (@list Z)) (players)) = 3)) (PreH12 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH13 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH14 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= ((i + 2 ) % ( 3 ) )) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_2 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (i < 3)) (PreH9 : (0 <= i)) (PreH10 : (i <= 3)) (PreH11 : (((@Zlength (@list Z)) (players)) = 3)) (PreH12 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH13 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH14 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((i + 2 ) % ( 3 ) ) < 3) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_3 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (i < 3)) (PreH9 : (0 <= i)) (PreH10 : (i <= 3)) (PreH11 : (((@Zlength (@list Z)) (players)) = 3)) (PreH12 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH13 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH14 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (i <> ((i + 2 ) % ( 3 ) )) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_4 :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH7 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH8 : (i < 3)) (PreH9 : (0 <= i)) (PreH10 : (i <= 3)) (PreH11 : (((@Zlength (@list Z)) (players)) = 3)) (PreH12 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH13 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH14 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
  **  ((( &( "g" ) )) # Ptr  |-> g)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
.

Definition solver_partial_solve_wit_2_aux :=
forall (players: (@list (@list Z))) (game_mem: (@list (@list (@option Z)))) (g: Z) (i: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) (PreH5 : ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )))) (PreH6 : (i < 3)) (PreH7 : (0 <= i)) (PreH8 : (i <= 3)) (PreH9 : (((@Zlength (@list Z)) (players)) = 3)) (PreH10 : (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) )) (PreH11 : (((@Zlength (@list (@option Z))) (game_mem)) = 3)) (PreH12 : forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0)))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) ))))),
  (CharArray2.mixed_full g 3 16 game_mem )
|--
  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= ((i + 2 ) % ( 3 ) )) ”
  &&  “ (((i + 2 ) % ( 3 ) ) < 3) ”
  &&  “ (i <> ((i + 2 ) % ( 3 ) )) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> (((((0 < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) /\ (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16)) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ (retval <> 0) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval <> 0) -> (Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) )) ”
  &&  “ ((retval = 0) -> ~((Beats ((@Znth (@list Z)) (i) (players) ((@nil Z))) ((@Znth (@list Z)) (((i + 1 ) % ( 3 ) )) (players) ((@nil Z))) ))) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 3) ”
  &&  “ (((@Zlength (@list Z)) (players)) = 3) ”
  &&  “ (Pre ((@Znth (@list Z)) (0) (players) ((@nil Z))) ((@Znth (@list Z)) (1) (players) ((@nil Z))) ((@Znth (@list Z)) (2) (players) ((@nil Z))) ) ”
  &&  “ (((@Zlength (@list (@option Z))) (game_mem)) = 3) ”
  &&  “ forall (row : Z), (((0 <= row) /\ (row < 3)) -> ((((((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))) < 16) /\ (((@Zlength (@option Z)) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z)))))) = 16)) /\ forall (col : Z), (((0 <= col) /\ (col < ((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z))))))) -> (((@Znth (@option Z)) (col) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (((@Znth Z) (col) (((@Znth (@list Z)) (row) (players) ((@nil Z)))) (0))))))) /\ (((@Znth (@option Z)) (((@Zlength Z) (((@Znth (@list Z)) (row) (players) ((@nil Z)))))) (((@Znth (@list (@option Z))) (row) (game_mem) ((@nil (@option Z))))) ((@None Z))) = ((@Some Z) (0))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> ~(((Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 1 ) % ( 3 ) )) (players) ((@nil Z))) ) /\ (Beats ((@Znth (@list Z)) (k) (players) ((@nil Z))) ((@Znth (@list Z)) (((k + 2 ) % ( 3 ) )) (players) ((@nil Z))) )))) ”
  &&  (CharArray2.mixed_full g 3 16 game_mem )
.

Definition solver_partial_solve_wit_2 := solver_partial_solve_wit_2_pure -> solver_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include string_Strategy_Correct.
Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_beats_safety_wit_1 : beats_safety_wit_1.
Axiom proof_of_beats_safety_wit_2 : beats_safety_wit_2.
Axiom proof_of_beats_safety_wit_3 : beats_safety_wit_3.
Axiom proof_of_beats_safety_wit_4 : beats_safety_wit_4.
Axiom proof_of_beats_safety_wit_5 : beats_safety_wit_5.
Axiom proof_of_beats_safety_wit_6 : beats_safety_wit_6.
Axiom proof_of_beats_safety_wit_7 : beats_safety_wit_7.
Axiom proof_of_beats_safety_wit_8 : beats_safety_wit_8.
Axiom proof_of_beats_safety_wit_9 : beats_safety_wit_9.
Axiom proof_of_beats_safety_wit_10 : beats_safety_wit_10.
Axiom proof_of_beats_safety_wit_11 : beats_safety_wit_11.
Axiom proof_of_beats_safety_wit_12 : beats_safety_wit_12.
Axiom proof_of_beats_safety_wit_13 : beats_safety_wit_13.
Axiom proof_of_beats_safety_wit_14 : beats_safety_wit_14.
Axiom proof_of_beats_return_wit_1 : beats_return_wit_1.
Axiom proof_of_beats_return_wit_2 : beats_return_wit_2.
Axiom proof_of_beats_return_wit_3 : beats_return_wit_3.
Axiom proof_of_beats_return_wit_4 : beats_return_wit_4.
Axiom proof_of_beats_return_wit_5 : beats_return_wit_5.
Axiom proof_of_beats_return_wit_6 : beats_return_wit_6.
Axiom proof_of_beats_return_wit_7 : beats_return_wit_7.
Axiom proof_of_beats_partial_solve_wit_1_pure : beats_partial_solve_wit_1_pure.
Axiom proof_of_beats_partial_solve_wit_1 : beats_partial_solve_wit_1.
Axiom proof_of_beats_partial_solve_wit_2_pure : beats_partial_solve_wit_2_pure.
Axiom proof_of_beats_partial_solve_wit_2 : beats_partial_solve_wit_2.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_return_wit_4 : solver_return_wit_4.
Axiom proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
