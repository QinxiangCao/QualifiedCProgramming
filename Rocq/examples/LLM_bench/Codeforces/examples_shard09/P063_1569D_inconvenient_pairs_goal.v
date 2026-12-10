From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib.
Require Import AUXLib.MonotonicList.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32;  * i32;  * i32; i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (x_lines: (@list Z)),
ALL (y_lines: (@list Z)),
ALL (people: (@list (Z * Z))),
ALL (person_x: (@list Z)),
ALL (person_y: (@list Z)),
HoareFun ([ * i32; i32;  * i32; i32;  * i32;  * i32; i32;  * i32;  * i32;  * i32;  * i32], i64)%ctype
  (fun '((_ as xs), ((_ as n), ((_ as ys), ((_ as m), ((_ as px), ((_ as py), ((_ as k), ((_ as va_grp), ((_ as va_key), ((_ as ha_grp), (_ as ha_key))))))))))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_lines 0)) /\ ((Znth i x_lines 0) <= 1000000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_lines 0)) /\ ((Znth i y_lines 0) <= 1000000))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < k)) -> ((((0 <= ((@fst Z Z) ((Znth i people inhabitant)))) /\ (((@fst Z Z) ((Znth i people inhabitant))) <= 1000000)) /\ (0 <= ((@snd Z Z) ((Znth i people inhabitant))))) /\ (((@snd Z Z) ((Znth i people inhabitant))) <= 1000000))) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < k)) -> (((Znth i person_x 0) = ((@fst Z Z) ((Znth i people inhabitant)))) /\ ((Znth i person_y 0) = ((@snd Z Z) ((Znth i people inhabitant)))))) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )))
  (fun '((_ as xs), ((_ as n), ((_ as ys), ((_ as m), ((_ as px), ((_ as py), ((_ as k), ((_ as va_grp), ((_ as va_key), ((_ as ha_grp), (_ as ha_key))))))))))) retval =>
  (“ (Spec x_lines y_lines people retval ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )))
  F.
End solver.
Module count_pairs.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], i64)%ctype :=
  fun F =>
ALL (groups: (@list Z)),
ALL (keys: (@list Z)),
ALL (cap: Z),
HoareFun ([ * i32;  * i32; i32], i64)%ctype
  (fun '((_ as grp), ((_ as key), (_ as cnt))) =>
  (“ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )))
  (fun '((_ as grp), ((_ as key), (_ as cnt))) retval =>
  (EX (groups_after: (@list Z))  (keys_after: (@list Z)) ,
  “ (((@Zlength Z) (groups_after)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_after)) = cnt) ”
  &&  “ (ParallelPermutation groups keys groups_after keys_after ) ”
  &&  “ (PairCountPrefix groups keys cnt retval ) ”
  &&  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )))
  F.
End count_pairs.
Module sort_items.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (groups: (@list Z)),
ALL (keys: (@list Z)),
ALL (cap: Z),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as grp), ((_ as key), (_ as cnt))) =>
  (“ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )))
  (fun '((_ as grp), ((_ as key), (_ as cnt))) (_ : unit) =>
  (EX (groups_after: (@list Z))  (keys_after: (@list Z)) ,
  “ (((@Zlength Z) (groups_after)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_after)) = cnt) ”
  &&  “ (ParallelPermutation groups keys groups_after keys_after ) ”
  &&  “ (ItemsIncreasing groups_after keys_after ) ”
  &&  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )))
  F.
End sort_items.
Module sift_items.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (groups: (@list Z)),
ALL (keys: (@list Z)),
ALL (n: Z),
ALL (cap: Z),
HoareFun ([ * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as grp), ((_ as key), ((_ as root), (_ as upper)))) =>
  (“ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= upper) ”
  &&  “ (HeapOrderedExceptAtFromItems groups keys root upper root ) ”
  &&  “ (ExtractionFrameItems groups keys (upper + 1 ) ) ”
  &&  (IntArray.full grp n groups )
  **  (IntArray.full key n keys )))
  (fun '((_ as grp), ((_ as key), ((_ as root), (_ as upper)))) (_ : unit) =>
  (EX (groups_after: (@list Z))  (keys_after: (@list Z)) ,
  “ (((@Zlength Z) (groups_after)) = n) ”
  &&  “ (((@Zlength Z) (keys_after)) = n) ”
  &&  “ (ParallelPermutation groups keys groups_after keys_after ) ”
  &&  “ (HeapParentsFromItems groups_after keys_after root upper ) ”
  &&  “ (ExtractionFrameItems groups_after keys_after (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_after)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_after)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_after )
  **  (IntArray.full key n keys_after )))
  F.
End sift_items.
Module item_less.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32], i32)%ctype
  (fun '((_ as grp1), ((_ as key1), ((_ as grp2), (_ as key2)))) =>
  (TT && emp ))
  (fun '((_ as grp1), ((_ as key1), ((_ as grp2), (_ as key2)))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (ItemLe4 grp2 key2 grp1 key1 ) ”
  &&  emp)
(orp
  (“ (retval <> 0) ”
  &&  “ (ItemLe4 grp1 key1 grp2 key2 ) ”
  &&  “ (grp1 <> grp2) ”
  &&  emp)
  (“ (retval <> 0) ”
  &&  “ (ItemLe4 grp1 key1 grp2 key2 ) ”
  &&  “ (key1 <> key2) ”
  &&  emp))))
  F.
End item_less.
Module strip.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (streets: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as s), ((_ as n), (_ as v))) =>
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  (IntArray.full s n streets )))
  (fun '((_ as s), ((_ as n), (_ as v))) retval =>
  (“ (StripIndex streets v retval ) ”
  &&  (IntArray.full s n streets )))
  F.
End strip.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module count_pairs.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_pairs" ) ) Specs.count_pairs.default.
End count_pairs.
Module sort_items.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_items" ) ) Specs.sort_items.default.
End sort_items.
Module sift_items.
Definition default : Assertion :=
  func_ptr_spec ( &( "sift_items" ) ) Specs.sift_items.default.
End sift_items.
Module item_less.
Definition default : Assertion :=
  func_ptr_spec ( &( "item_less" ) ) Specs.item_less.default.
End item_less.
Module strip.
Definition default : Assertion :=
  func_ptr_spec ( &( "strip" ) ) Specs.strip.default.
End strip.
End FnPtrSpec.

(*----- Function strip -----*)

Definition strip_safety_wit_1 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Z) (streets)) = n)) (PreH4 : (mono_inc streets )) (PreH5 : ((Znth 0 streets 0) = 0)) (PreH6 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH7 : (0 <= v)) (PreH8 : (v <= 1000000)),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "lo" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full s n streets )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition strip_safety_wit_2 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Z) (streets)) = n)) (PreH4 : (mono_inc streets )) (PreH5 : ((Znth 0 streets 0) = 0)) (PreH6 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH7 : (0 <= v)) (PreH8 : (v <= 1000000)),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "lo" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full s n streets )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_3 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Z) (streets)) = n)) (PreH4 : (mono_inc streets )) (PreH5 : ((Znth 0 streets 0) = 0)) (PreH6 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH7 : (0 <= v)) (PreH8 : (v <= 1000000)),
  ((( &( "lo" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  (IntArray.full s n streets )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition strip_safety_wit_4 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
).

Definition strip_safety_wit_4_split_goal_1 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition strip_safety_wit_4_split_goal_2 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition strip_safety_wit_5 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((((hi - lo ) + 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition strip_safety_wit_6 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (((hi - lo ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((hi - lo ) + 1 )) ”
.

Definition strip_safety_wit_7 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((hi - lo ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hi - lo )) ”
.

Definition strip_safety_wit_8 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_9 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition strip_safety_wit_10 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
).

Definition strip_safety_wit_10_split_goal_1 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition strip_safety_wit_10_split_goal_2 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition strip_safety_wit_11 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((((hi - lo ) + 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition strip_safety_wit_12 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (((hi - lo ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((hi - lo ) + 1 )) ”
.

Definition strip_safety_wit_13 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((hi - lo ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hi - lo )) ”
.

Definition strip_safety_wit_14 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_15 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition strip_safety_wit_16 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
).

Definition strip_safety_wit_16_split_goal_1 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition strip_safety_wit_16_split_goal_2 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition strip_safety_wit_17 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((((hi - lo ) + 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition strip_safety_wit_18 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (((hi - lo ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((hi - lo ) + 1 )) ”
.

Definition strip_safety_wit_19 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ ((hi - lo ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hi - lo )) ”
.

Definition strip_safety_wit_20 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_21 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition strip_safety_wit_22 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
.

Definition strip_safety_wit_23 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_24 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
.

Definition strip_safety_wit_25 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_26 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
.

Definition strip_safety_wit_27 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_28 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition strip_safety_wit_29 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition strip_safety_wit_30 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition strip_safety_wit_31 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_32 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_safety_wit_33 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition strip_entail_wit_1 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Z) (streets)) = n)) (PreH4 : (mono_inc streets )) (PreH5 : ((Znth 0 streets 0) = 0)) (PreH6 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH7 : (0 <= v)) (PreH8 : (v <= 1000000)),
  (IntArray.full s n streets )
|--
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((Znth 0 streets 0) <= v) ”
  &&  “ (v = (Znth (n - 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((Znth 0 streets 0) <= v) ”
  &&  “ ((n - 1 ) = (n - 1 )) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ ((Znth 0 streets 0) <= v) ”
  &&  “ (v < (Znth ((n - 1 ) + 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
.

Definition strip_entail_wit_2_1 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  (“ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi <= INT_MAX) ”
  &&  “ (lo <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi >= INT_MIN) ”
  &&  “ (lo >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo < hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v = (Znth hi streets 0)) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets ))
  ||
  (EX (lo_2: Z)  (hi_2: Z) ,
  “ (0 <= (lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi_2 <= INT_MAX) ”
  &&  “ (lo_2 <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi_2 >= INT_MIN) ”
  &&  “ (lo_2 >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo_2 < hi_2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo_2) ”
  &&  “ (lo_2 <= hi_2) ”
  &&  “ (hi_2 < n) ”
  &&  “ ((Znth lo_2 streets 0) <= v) ”
  &&  “ (hi_2 = (n - 1 )) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo_2)
  **  ((( &( "hi" ) )) # Int  |-> hi_2)
  **  (IntArray.full s n streets ))
  ||
  (EX (lo_3: Z)  (hi_3: Z) ,
  “ (0 <= (lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi_3 <= INT_MAX) ”
  &&  “ (lo_3 <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi_3 >= INT_MIN) ”
  &&  “ (lo_3 >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo_3 < hi_3) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo_3) ”
  &&  “ (lo_3 <= hi_3) ”
  &&  “ (hi_3 < n) ”
  &&  “ ((Znth lo_3 streets 0) <= v) ”
  &&  “ (v < (Znth (hi_3 + 1 ) streets 0)) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo_3)
  **  ((( &( "hi" ) )) # Int  |-> hi_3)
  **  (IntArray.full s n streets ))
.

Definition strip_entail_wit_2_2 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  (EX (lo_2: Z)  (hi_2: Z) ,
  “ (0 <= (lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi_2 <= INT_MAX) ”
  &&  “ (lo_2 <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi_2 >= INT_MIN) ”
  &&  “ (lo_2 >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo_2 < hi_2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo_2) ”
  &&  “ (lo_2 <= hi_2) ”
  &&  “ (hi_2 < n) ”
  &&  “ ((Znth lo_2 streets 0) <= v) ”
  &&  “ (v = (Znth hi_2 streets 0)) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo_2)
  **  ((( &( "hi" ) )) # Int  |-> hi_2)
  **  (IntArray.full s n streets ))
  ||
  (“ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi <= INT_MAX) ”
  &&  “ (lo <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi >= INT_MIN) ”
  &&  “ (lo >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo < hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (hi = (n - 1 )) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets ))
  ||
  (EX (lo_3: Z)  (hi_3: Z) ,
  “ (0 <= (lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi_3 <= INT_MAX) ”
  &&  “ (lo_3 <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi_3 >= INT_MIN) ”
  &&  “ (lo_3 >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo_3 < hi_3) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo_3) ”
  &&  “ (lo_3 <= hi_3) ”
  &&  “ (hi_3 < n) ”
  &&  “ ((Znth lo_3 streets 0) <= v) ”
  &&  “ (v < (Znth (hi_3 + 1 ) streets 0)) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo_3)
  **  ((( &( "hi" ) )) # Int  |-> hi_3)
  **  (IntArray.full s n streets ))
.

Definition strip_entail_wit_2_3 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets )
|--
  (EX (lo_2: Z)  (hi_2: Z) ,
  “ (0 <= (lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi_2 <= INT_MAX) ”
  &&  “ (lo_2 <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi_2 >= INT_MIN) ”
  &&  “ (lo_2 >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo_2 < hi_2) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo_2) ”
  &&  “ (lo_2 <= hi_2) ”
  &&  “ (hi_2 < n) ”
  &&  “ ((Znth lo_2 streets 0) <= v) ”
  &&  “ (v = (Znth hi_2 streets 0)) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo_2 + (((hi_2 - lo_2 ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo_2)
  **  ((( &( "hi" ) )) # Int  |-> hi_2)
  **  (IntArray.full s n streets ))
  ||
  (EX (lo_3: Z)  (hi_3: Z) ,
  “ (0 <= (lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi_3 <= INT_MAX) ”
  &&  “ (lo_3 <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi_3 >= INT_MIN) ”
  &&  “ (lo_3 >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo_3 < hi_3) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo_3) ”
  &&  “ (lo_3 <= hi_3) ”
  &&  “ (hi_3 < n) ”
  &&  “ ((Znth lo_3 streets 0) <= v) ”
  &&  “ (hi_3 = (n - 1 )) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo_3 + (((hi_3 - lo_3 ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo_3)
  **  ((( &( "hi" ) )) # Int  |-> hi_3)
  **  (IntArray.full s n streets ))
  ||
  (“ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi <= INT_MAX) ”
  &&  “ (lo <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi >= INT_MIN) ”
  &&  “ (lo >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo < hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v < (Znth (hi + 1 ) streets 0)) ”
  &&  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "v" ) )) # Int  |-> v)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full s n streets ))
.

Definition strip_entail_wit_3_1 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
|--
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (v = (Znth hi streets 0)) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (hi = (n - 1 )) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (v < (Znth (hi + 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
.

Definition strip_entail_wit_3_2 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
|--
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (v = (Znth hi streets 0)) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (hi = (n - 1 )) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (v < (Znth (hi + 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
.

Definition strip_entail_wit_3_3 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
|--
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (v = (Znth hi streets 0)) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (hi = (n - 1 )) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) <= v) ”
  &&  “ (v < (Znth (hi + 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
.

Definition strip_entail_wit_3_4 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
|--
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v = (Znth ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v < (Znth (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) + 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
.

Definition strip_entail_wit_3_5 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
|--
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v = (Znth ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v < (Znth (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) + 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
.

Definition strip_entail_wit_3_6 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0) > v)) (PreH2 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH3 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Z) (streets)) = n)) (PreH14 : (mono_inc streets )) (PreH15 : ((Znth 0 streets 0) = 0)) (PreH16 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH17 : (0 <= v)) (PreH18 : (v <= 1000000)) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets 0) <= v)) (PreH23 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
|--
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v = (Znth ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
  ||
  (“ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v < (Znth (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) + 1 ) streets 0)) ”
  &&  (IntArray.full s n streets ))
.

Definition strip_return_wit_1 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
|--
  “ (StripIndex streets v (-1) ) ”
  &&  (IntArray.full s n streets )
) \/
(
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v < (Znth (hi + 1 ) streets 0))),
  TT && emp 
|--
  “ (StripIndex streets v (-1) ) ”
  &&  emp
).

Definition strip_return_wit_1_split_goal_1 :=
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v < (Znth (hi + 1 ) streets 0))),
  (StripIndex streets v (-1) )
.

Definition strip_return_wit_2 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
|--
  “ (StripIndex streets v (-1) ) ”
  &&  (IntArray.full s n streets )
) \/
(
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (hi = (n - 1 ))),
  TT && emp 
|--
  “ (StripIndex streets v (-1) ) ”
  &&  emp
).

Definition strip_return_wit_2_split_goal_1 :=
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (hi = (n - 1 ))),
  (StripIndex streets v (-1) )
.

Definition strip_return_wit_3 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
|--
  “ (StripIndex streets v (-1) ) ”
  &&  (IntArray.full s n streets )
) \/
(
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v = (Znth hi streets 0))),
  TT && emp 
|--
  “ (StripIndex streets v (-1) ) ”
  &&  emp
).

Definition strip_return_wit_3_split_goal_1 :=
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v = (Znth hi streets 0))),
  (StripIndex streets v (-1) )
.

Definition strip_return_wit_4 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
|--
  “ (StripIndex streets v lo ) ”
  &&  (IntArray.full s n streets )
) \/
(
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v < (Znth (hi + 1 ) streets 0))),
  TT && emp 
|--
  “ (StripIndex streets v lo ) ”
  &&  emp
).

Definition strip_return_wit_4_split_goal_1 :=
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v < (Znth (hi + 1 ) streets 0))),
  (StripIndex streets v lo )
.

Definition strip_return_wit_5 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
|--
  “ (StripIndex streets v lo ) ”
  &&  (IntArray.full s n streets )
) \/
(
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (hi = (n - 1 ))),
  TT && emp 
|--
  “ (StripIndex streets v lo ) ”
  &&  emp
).

Definition strip_return_wit_5_split_goal_1 :=
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (hi = (n - 1 ))),
  (StripIndex streets v lo )
.

Definition strip_return_wit_6 :=
(
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
|--
  “ (StripIndex streets v lo ) ”
  &&  (IntArray.full s n streets )
) \/
(
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v = (Znth hi streets 0))),
  TT && emp 
|--
  “ (StripIndex streets v lo ) ”
  &&  emp
).

Definition strip_return_wit_6_split_goal_1 :=
forall (streets: (@list Z)) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : ((Znth lo streets 0) <> v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (streets)) = n)) (PreH6 : (mono_inc streets )) (PreH7 : ((Znth 0 streets 0) = 0)) (PreH8 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH9 : (0 <= v)) (PreH10 : (v <= 1000000)) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets 0) <= v)) (PreH15 : (v = (Znth hi streets 0))),
  (StripIndex streets v lo )
.

Definition strip_partial_solve_wit_1 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH2 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (lo < hi)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Z) (streets)) = n)) (PreH13 : (mono_inc streets )) (PreH14 : ((Znth 0 streets 0) = 0)) (PreH15 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH16 : (0 <= v)) (PreH17 : (v <= 1000000)) (PreH18 : (0 <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi < n)) (PreH21 : ((Znth lo streets 0) <= v)) (PreH22 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi <= INT_MAX) ”
  &&  “ (lo <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi >= INT_MIN) ”
  &&  “ (lo >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo < hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v = (Znth hi streets 0)) ”
  &&  (((s + ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) * sizeof(INT)))) # Int  |-> (Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0))
  **  (IntArray.missing_i s (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) 0 n streets )
.

Definition strip_partial_solve_wit_2 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH2 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (lo < hi)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Z) (streets)) = n)) (PreH13 : (mono_inc streets )) (PreH14 : ((Znth 0 streets 0) = 0)) (PreH15 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH16 : (0 <= v)) (PreH17 : (v <= 1000000)) (PreH18 : (0 <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi < n)) (PreH21 : ((Znth lo streets 0) <= v)) (PreH22 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi <= INT_MAX) ”
  &&  “ (lo <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi >= INT_MIN) ”
  &&  “ (lo >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo < hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (hi = (n - 1 )) ”
  &&  (((s + ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) * sizeof(INT)))) # Int  |-> (Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0))
  **  (IntArray.missing_i s (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) 0 n streets )
.

Definition strip_partial_solve_wit_3 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))) (PreH2 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (lo < hi)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Z) (streets)) = n)) (PreH13 : (mono_inc streets )) (PreH14 : ((Znth 0 streets 0) = 0)) (PreH15 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH16 : (0 <= v)) (PreH17 : (v <= 1000000)) (PreH18 : (0 <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi < n)) (PreH21 : ((Znth lo streets 0) <= v)) (PreH22 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) < n) ”
  &&  “ (hi <= INT_MAX) ”
  &&  “ (lo <= INT_MAX) ”
  &&  “ (v <= INT_MAX) ”
  &&  “ (hi >= INT_MIN) ”
  &&  “ (lo >= INT_MIN) ”
  &&  “ (v >= INT_MIN) ”
  &&  “ (lo < hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v < (Znth (hi + 1 ) streets 0)) ”
  &&  (((s + ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) * sizeof(INT)))) # Int  |-> (Znth (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) streets 0))
  **  (IntArray.missing_i s (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) 0 n streets )
.

Definition strip_partial_solve_wit_4 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v = (Znth hi streets 0))),
  (IntArray.full s n streets )
|--
  “ (lo >= hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v = (Znth hi streets 0)) ”
  &&  (((s + (lo * sizeof(INT)))) # Int  |-> (Znth lo streets 0))
  **  (IntArray.missing_i s lo 0 n streets )
.

Definition strip_partial_solve_wit_5 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (hi = (n - 1 ))),
  (IntArray.full s n streets )
|--
  “ (lo >= hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (hi = (n - 1 )) ”
  &&  (((s + (lo * sizeof(INT)))) # Int  |-> (Znth lo streets 0))
  **  (IntArray.missing_i s lo 0 n streets )
.

Definition strip_partial_solve_wit_6 :=
forall (streets: (@list Z)) (s: Z) (n: Z) (v: Z) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (streets)) = n)) (PreH5 : (mono_inc streets )) (PreH6 : ((Znth 0 streets 0) = 0)) (PreH7 : ((Znth (n - 1 ) streets 0) = 1000000)) (PreH8 : (0 <= v)) (PreH9 : (v <= 1000000)) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets 0) <= v)) (PreH14 : (v < (Znth (hi + 1 ) streets 0))),
  (IntArray.full s n streets )
|--
  “ (lo >= hi) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (streets)) = n) ”
  &&  “ (mono_inc streets ) ”
  &&  “ ((Znth 0 streets 0) = 0) ”
  &&  “ ((Znth (n - 1 ) streets 0) = 1000000) ”
  &&  “ (0 <= v) ”
  &&  “ (v <= 1000000) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < n) ”
  &&  “ ((Znth lo streets 0) <= v) ”
  &&  “ (v < (Znth (hi + 1 ) streets 0)) ”
  &&  (((s + (lo * sizeof(INT)))) # Int  |-> (Znth lo streets 0))
  **  (IntArray.missing_i s lo 0 n streets )
.

(*----- Function item_less -----*)

Definition item_less_return_wit_1 :=
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (grp1 < grp2)),
  TT && emp 
|--
  (“ (1 <> 0) ”
  &&  “ (ItemLe4 grp1 key1 grp2 key2 ) ”
  &&  “ (grp1 <> grp2) ”
  &&  emp)
  ||
  (“ (1 <> 0) ”
  &&  “ (ItemLe4 grp1 key1 grp2 key2 ) ”
  &&  “ (key1 <> key2) ”
  &&  emp)
.

Definition item_less_return_wit_2 :=
(
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (key1 >= key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ (ItemLe4 grp2 key2 grp1 key1 ) ”
  &&  emp
) \/
(
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (key1 >= key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)),
  TT && emp 
|--
  “ (ItemLe4 grp1 key2 grp1 key1 ) ”
  &&  emp
).

Definition item_less_return_wit_2_split_goal_1 :=
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (key1 >= key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)),
  (ItemLe4 grp1 key2 grp1 key1 )
.

Definition item_less_return_wit_3 :=
(
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (key1 < key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)),
  TT && emp 
|--
  “ (1 <> 0) ”
  &&  “ (ItemLe4 grp1 key1 grp2 key2 ) ”
  &&  “ (key1 <> key2) ”
  &&  emp
) \/
(
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (key1 < key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)),
  TT && emp 
|--
  “ (ItemLe4 grp1 key1 grp1 key2 ) ”
  &&  emp
).

Definition item_less_return_wit_3_split_goal_1 :=
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (key1 < key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)),
  (ItemLe4 grp1 key1 grp1 key2 )
.

Definition item_less_return_wit_4 :=
(
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (grp1 <> grp2)) (PreH2 : (grp1 >= grp2)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ (ItemLe4 grp2 key2 grp1 key1 ) ”
  &&  emp
) \/
(
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (grp1 <> grp2)) (PreH2 : (grp1 >= grp2)),
  TT && emp 
|--
  “ (ItemLe4 grp2 key2 grp1 key1 ) ”
  &&  emp
).

Definition item_less_return_wit_4_split_goal_1 :=
forall (grp1: Z) (key1: Z) (grp2: Z) (key2: Z)  (PreH1 : (grp1 <> grp2)) (PreH2 : (grp1 >= grp2)),
  (ItemLe4 grp2 key2 grp1 key1 )
.

(*----- Function sift_items -----*)

Definition sift_items_safety_wit_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation groups keys groups_now keys_now )) (PreH13 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH14 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH15 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH16 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * root_2 ) + 1 )) ”
.

Definition sift_items_safety_wit_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation groups keys groups_now keys_now )) (PreH13 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH14 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH15 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH16 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ ((2 * root_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * root_2 )) ”
.

Definition sift_items_safety_wit_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation groups keys groups_now keys_now )) (PreH13 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH14 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH15 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH16 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sift_items_safety_wit_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= ((2 * root_2 ) + 1 ))) (PreH11 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH12 : (ParallelPermutation groups keys groups_now keys_now )) (PreH13 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH14 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH15 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH16 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_items_safety_wit_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * root_2 ) + 1 )) ”
.

Definition sift_items_safety_wit_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ ((2 * root_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * root_2 )) ”
.

Definition sift_items_safety_wit_7 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sift_items_safety_wit_8 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "child" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_items_safety_wit_9 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_items_safety_wit_10 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) <= upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_items_safety_wit_11 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_items_safety_wit_12 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_items_safety_wit_13 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_items_safety_wit_14 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_items_safety_wit_15 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ False ”
.

Definition sift_items_safety_wit_16 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ False ”
.

Definition sift_items_safety_wit_17 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) )) (PreH4 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH5 : (((2 * root_2 ) + 1 ) <= upper)) (PreH6 : (0 <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Z) (groups_now)) = n)) (PreH11 : (((@Zlength Z) (keys_now)) = n)) (PreH12 : (0 <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : (0 <= ((2 * root_2 ) + 1 ))) (PreH16 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ False ”
.

Definition sift_items_safety_wit_18 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_items_safety_wit_19 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_items_safety_wit_20 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((2 * root_2 ) + 1 ) + 1 )) ”
.

Definition sift_items_safety_wit_21 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "child" ) )) # Int  |-> ((2 * root_2 ) + 1 ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sift_items_safety_wit_22 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth child groups_now 0) (Znth child keys_now 0) (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) )) (PreH4 : (0 <= upper)) (PreH5 : (upper < n)) (PreH6 : (n <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups_now)) = n)) (PreH9 : (((@Zlength Z) (keys_now)) = n)) (PreH10 : (0 <= root)) (PreH11 : (root <= root_2)) (PreH12 : (root_2 <= upper)) (PreH13 : (0 <= child)) (PreH14 : (child <= upper)) (PreH15 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH16 : (ParallelPermutation groups keys groups_now keys_now )) (PreH17 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH18 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH19 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH20 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  ((( &( "child" ) )) # Int  |-> child)
|--
  “ False ”
.

Definition sift_items_safety_wit_23 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  ((( &( "child" ) )) # Int  |-> child)
|--
  “ False ”
.

Definition sift_items_safety_wit_24 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  ((( &( "root" ) )) # Int  |-> root_2)
  **  ((( &( "child" ) )) # Int  |-> child)
|--
  “ False ”
.

Definition sift_items_entail_wit_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = n)) (PreH6 : (((@Zlength Z) (keys)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= upper)) (PreH9 : (HeapOrderedExceptAtFromItems groups keys root upper root )) (PreH10 : (ExtractionFrameItems groups keys (upper + 1 ) )),
  (IntArray.full grp n groups )
  **  (IntArray.full key n keys )
|--
  EX (groups_now: (@list Z))  (keys_now: (@list Z)) ,
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root) ”
  &&  “ (root <= upper) ”
  &&  “ (0 <= ((2 * root ) + 1 )) ”
  &&  “ (((2 * root ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = n)) (PreH6 : (((@Zlength Z) (keys)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= upper)) (PreH9 : (HeapOrderedExceptAtFromItems groups keys root upper root )) (PreH10 : (ExtractionFrameItems groups keys (upper + 1 ) )),
  TT && emp 
|--
  “ (SiftChildrenBelowParentItems groups keys root upper root ) ”
  &&  “ (ParallelPermutation groups keys groups keys ) ”
  &&  emp
).

Definition sift_items_entail_wit_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = n)) (PreH6 : (((@Zlength Z) (keys)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= upper)) (PreH9 : (HeapOrderedExceptAtFromItems groups keys root upper root )) (PreH10 : (ExtractionFrameItems groups keys (upper + 1 ) )),
  (SiftChildrenBelowParentItems groups keys root upper root )
.

Definition sift_items_entail_wit_1_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = n)) (PreH6 : (((@Zlength Z) (keys)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= upper)) (PreH9 : (HeapOrderedExceptAtFromItems groups keys root upper root )) (PreH10 : (ExtractionFrameItems groups keys (upper + 1 ) )),
  (ParallelPermutation groups keys groups keys )
.

Definition sift_items_entail_wit_2_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) > upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) > upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_entail_wit_2_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  (“ ((((2 * root_2 ) + 1 ) + 1 ) > upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now ))
  ||
  (“ (retval = 0) ”
  &&  “ (retval = 0) ”
  &&  “ (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) ) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now ))
.

Definition sift_items_entail_wit_2_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  (“ ((((2 * root_2 ) + 1 ) + 1 ) > upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now ))
  ||
  (“ (retval = 0) ”
  &&  “ (retval = 0) ”
  &&  “ (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) ) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now ))
.

Definition sift_items_entail_wit_2_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) )) (PreH4 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH5 : (((2 * root_2 ) + 1 ) <= upper)) (PreH6 : (0 <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Z) (groups_now)) = n)) (PreH11 : (((@Zlength Z) (keys_now)) = n)) (PreH12 : (0 <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : (0 <= ((2 * root_2 ) + 1 ))) (PreH16 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  “ (retval = 0) ”
  &&  “ (retval = 0) ”
  &&  “ (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) ) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
.

Definition sift_items_entail_wit_3_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  (“ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) ) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now ))
  ||
  (“ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) ) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now ))
.

Definition sift_items_entail_wit_3_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  (“ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) ) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now ))
  ||
  (“ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) ) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now ))
.

Definition sift_items_entail_wit_3_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) )) (PreH4 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH5 : (((2 * root_2 ) + 1 ) <= upper)) (PreH6 : (0 <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Z) (groups_now)) = n)) (PreH11 : (((@Zlength Z) (keys_now)) = n)) (PreH12 : (0 <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : (0 <= ((2 * root_2 ) + 1 ))) (PreH16 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  (“ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) ) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now ))
  ||
  (“ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) ) ”
  &&  “ ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0)) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now ))
.

Definition sift_items_entail_wit_4_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= (((2 * root_2 ) + 1 ) + 1 )) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper (((2 * root_2 ) + 1 ) + 1 ) ) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now_2 )
  **  (IntArray.full key n keys_now_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  TT && emp 
|--
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper (((2 * root_2 ) + 1 ) + 1 ) ) ”
  &&  emp
).

Definition sift_items_entail_wit_4_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) keys_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (SelectedLargerChildItems groups_now keys_now root_2 upper (((2 * root_2 ) + 1 ) + 1 ) )
.

Definition sift_items_entail_wit_4_2 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= (((2 * root_2 ) + 1 ) + 1 )) ”
  &&  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper (((2 * root_2 ) + 1 ) + 1 ) ) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now_2 )
  **  (IntArray.full key n keys_now_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  TT && emp 
|--
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper (((2 * root_2 ) + 1 ) + 1 ) ) ”
  &&  emp
).

Definition sift_items_entail_wit_4_2_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) )) (PreH4 : ((Znth ((2 * root_2 ) + 1 ) groups_now 0) <> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))) (PreH5 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH6 : (((2 * root_2 ) + 1 ) <= upper)) (PreH7 : (0 <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups_now)) = n)) (PreH12 : (((@Zlength Z) (keys_now)) = n)) (PreH13 : (0 <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : (0 <= ((2 * root_2 ) + 1 ))) (PreH17 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH23 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (SelectedLargerChildItems groups_now keys_now root_2 upper (((2 * root_2 ) + 1 ) + 1 ) )
.

Definition sift_items_entail_wit_4_3 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) > upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper ((2 * root_2 ) + 1 ) ) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now_2 )
  **  (IntArray.full key n keys_now_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) > upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  TT && emp 
|--
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper ((2 * root_2 ) + 1 ) ) ”
  &&  emp
).

Definition sift_items_entail_wit_4_3_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) > upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (SelectedLargerChildItems groups_now keys_now root_2 upper ((2 * root_2 ) + 1 ) )
.

Definition sift_items_entail_wit_4_4 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) )) (PreH4 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH5 : (((2 * root_2 ) + 1 ) <= upper)) (PreH6 : (0 <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Z) (groups_now)) = n)) (PreH11 : (((@Zlength Z) (keys_now)) = n)) (PreH12 : (0 <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : (0 <= ((2 * root_2 ) + 1 ))) (PreH16 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper ((2 * root_2 ) + 1 ) ) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now_2 )
  **  (IntArray.full key n keys_now_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) )) (PreH4 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH5 : (((2 * root_2 ) + 1 ) <= upper)) (PreH6 : (0 <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Z) (groups_now)) = n)) (PreH11 : (((@Zlength Z) (keys_now)) = n)) (PreH12 : (0 <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : (0 <= ((2 * root_2 ) + 1 ))) (PreH16 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  TT && emp 
|--
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper ((2 * root_2 ) + 1 ) ) ”
  &&  emp
).

Definition sift_items_entail_wit_4_4_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0) (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0) (Znth ((2 * root_2 ) + 1 ) groups_now 0) (Znth ((2 * root_2 ) + 1 ) keys_now 0) )) (PreH4 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH5 : (((2 * root_2 ) + 1 ) <= upper)) (PreH6 : (0 <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Z) (groups_now)) = n)) (PreH11 : (((@Zlength Z) (keys_now)) = n)) (PreH12 : (0 <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : (0 <= ((2 * root_2 ) + 1 ))) (PreH16 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (SelectedLargerChildItems groups_now keys_now root_2 upper ((2 * root_2 ) + 1 ) )
.

Definition sift_items_entail_wit_5_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
  **  ((( &( "t" ) )) # Int  |-> (Znth root_2 keys_now 0))
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < child) ”
  &&  “ (child <= upper) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper child ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper child ) ”
  &&  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now_2 )
  **  (IntArray.full key n keys_now_2 )
  **  ((( &( "t" ) )) # Int  |->_)
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  TT && emp 
|--
  “ (((@sublist Z) ((upper + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))))) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))))) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (ExtractionFrameItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) (upper + 1 ) ) ”
  &&  “ (SiftChildrenBelowParentItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) root upper child ) ”
  &&  “ (HeapOrderedExceptAtFromItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) root upper child ) ”
  &&  “ (ParallelPermutation groups keys ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) ) ”
  &&  “ (root_2 < child) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))))) = n) ”
  &&  emp
).

Definition sift_items_entail_wit_5_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (((@sublist Z) ((upper + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))))) = ((@sublist Z) ((upper + 1 )) (n) (keys)))
.

Definition sift_items_entail_wit_5_1_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (((@sublist Z) ((upper + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))))) = ((@sublist Z) ((upper + 1 )) (n) (groups)))
.

Definition sift_items_entail_wit_5_1_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (ExtractionFrameItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) (upper + 1 ) )
.

Definition sift_items_entail_wit_5_1_split_goal_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (SiftChildrenBelowParentItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) root upper child )
.

Definition sift_items_entail_wit_5_1_split_goal_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (HeapOrderedExceptAtFromItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) root upper child )
.

Definition sift_items_entail_wit_5_1_split_goal_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (ParallelPermutation groups keys ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) )
.

Definition sift_items_entail_wit_5_1_split_goal_7 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (root_2 < child)
.

Definition sift_items_entail_wit_5_1_split_goal_8 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))))) = n)
.

Definition sift_items_entail_wit_5_1_split_goal_9 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))))) = n)
.

Definition sift_items_entail_wit_5_2 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
  **  ((( &( "t" ) )) # Int  |-> (Znth root_2 keys_now 0))
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 < child) ”
  &&  “ (child <= upper) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper child ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper child ) ”
  &&  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now_2 )
  **  (IntArray.full key n keys_now_2 )
  **  ((( &( "t" ) )) # Int  |->_)
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  TT && emp 
|--
  “ (((@sublist Z) ((upper + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))))) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))))) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (ExtractionFrameItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) (upper + 1 ) ) ”
  &&  “ (SiftChildrenBelowParentItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) root upper child ) ”
  &&  “ (HeapOrderedExceptAtFromItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) root upper child ) ”
  &&  “ (ParallelPermutation groups keys ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) ) ”
  &&  “ (root_2 < child) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))))) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))))) = n) ”
  &&  emp
).

Definition sift_items_entail_wit_5_2_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (((@sublist Z) ((upper + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))))) = ((@sublist Z) ((upper + 1 )) (n) (keys)))
.

Definition sift_items_entail_wit_5_2_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (((@sublist Z) ((upper + 1 )) (n) (((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))))) = ((@sublist Z) ((upper + 1 )) (n) (groups)))
.

Definition sift_items_entail_wit_5_2_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (ExtractionFrameItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) (upper + 1 ) )
.

Definition sift_items_entail_wit_5_2_split_goal_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (SiftChildrenBelowParentItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) root upper child )
.

Definition sift_items_entail_wit_5_2_split_goal_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (HeapOrderedExceptAtFromItems ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) root upper child )
.

Definition sift_items_entail_wit_5_2_split_goal_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (ParallelPermutation groups keys ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) ((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))) )
.

Definition sift_items_entail_wit_5_2_split_goal_7 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (root_2 < child)
.

Definition sift_items_entail_wit_5_2_split_goal_8 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 keys_now 0)) (((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)))))) = n)
.

Definition sift_items_entail_wit_5_2_split_goal_9 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (((@Zlength Z) (((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))))) = n)
.

Definition sift_items_entail_wit_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < child)) (PreH10 : (child <= upper)) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper child )) (PreH13 : (SiftChildrenBelowParentItems groups_now keys_now root upper child )) (PreH14 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH15 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH16 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (0 <= ((2 * child ) + 1 )) ”
  &&  “ (((2 * child ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper child ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper child ) ”
  &&  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now_2)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_now_2 )
  **  (IntArray.full key n keys_now_2 )
.

Definition sift_items_return_wit_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth child groups_now 0) (Znth child keys_now 0) (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) )) (PreH4 : (0 <= upper)) (PreH5 : (upper < n)) (PreH6 : (n <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups_now)) = n)) (PreH9 : (((@Zlength Z) (keys_now)) = n)) (PreH10 : (0 <= root)) (PreH11 : (root <= root_2)) (PreH12 : (root_2 <= upper)) (PreH13 : (0 <= child)) (PreH14 : (child <= upper)) (PreH15 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH16 : (ParallelPermutation groups keys groups_now keys_now )) (PreH17 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH18 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH19 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH20 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  EX (groups_after: (@list Z))  (keys_after: (@list Z)) ,
  “ (((@Zlength Z) (groups_after)) = n) ”
  &&  “ (((@Zlength Z) (keys_after)) = n) ”
  &&  “ (ParallelPermutation groups keys groups_after keys_after ) ”
  &&  “ (HeapParentsFromItems groups_after keys_after root upper ) ”
  &&  “ (ExtractionFrameItems groups_after keys_after (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_after)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_after)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_after )
  **  (IntArray.full key n keys_after )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth child groups_now 0) (Znth child keys_now 0) (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) )) (PreH4 : (0 <= upper)) (PreH5 : (upper < n)) (PreH6 : (n <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups_now)) = n)) (PreH9 : (((@Zlength Z) (keys_now)) = n)) (PreH10 : (0 <= root)) (PreH11 : (root <= root_2)) (PreH12 : (root_2 <= upper)) (PreH13 : (0 <= child)) (PreH14 : (child <= upper)) (PreH15 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH16 : (ParallelPermutation groups keys groups_now keys_now )) (PreH17 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH18 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH19 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH20 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  TT && emp 
|--
  “ (HeapParentsFromItems groups_now keys_now root upper ) ”
  &&  emp
).

Definition sift_items_return_wit_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : (ItemLe4 (Znth child groups_now 0) (Znth child keys_now 0) (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) )) (PreH4 : (0 <= upper)) (PreH5 : (upper < n)) (PreH6 : (n <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups_now)) = n)) (PreH9 : (((@Zlength Z) (keys_now)) = n)) (PreH10 : (0 <= root)) (PreH11 : (root <= root_2)) (PreH12 : (root_2 <= upper)) (PreH13 : (0 <= child)) (PreH14 : (child <= upper)) (PreH15 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH16 : (ParallelPermutation groups keys groups_now keys_now )) (PreH17 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH18 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH19 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH20 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (HeapParentsFromItems groups_now keys_now root upper )
.

Definition sift_items_return_wit_2 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) > upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  EX (groups_after: (@list Z))  (keys_after: (@list Z)) ,
  “ (((@Zlength Z) (groups_after)) = n) ”
  &&  “ (((@Zlength Z) (keys_after)) = n) ”
  &&  “ (ParallelPermutation groups keys groups_after keys_after ) ”
  &&  “ (HeapParentsFromItems groups_after keys_after root upper ) ”
  &&  “ (ExtractionFrameItems groups_after keys_after (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_after)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_after)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full grp n groups_after )
  **  (IntArray.full key n keys_after )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) > upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  TT && emp 
|--
  “ (HeapParentsFromItems groups_now keys_now root upper ) ”
  &&  emp
).

Definition sift_items_return_wit_2_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : (((2 * root_2 ) + 1 ) > upper)) (PreH2 : (0 <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_now)) = n)) (PreH7 : (((@Zlength Z) (keys_now)) = n)) (PreH8 : (0 <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : (0 <= ((2 * root_2 ) + 1 ))) (PreH12 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (HeapParentsFromItems groups_now keys_now root upper )
.

Definition sift_items_partial_solve_wit_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * root_2 ) + 1 ) groups_now 0))
  **  (IntArray.missing_i grp ((2 * root_2 ) + 1 ) 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (((2 * root_2 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth ((2 * root_2 ) + 1 ) keys_now 0))
  **  (IntArray.missing_i key ((2 * root_2 ) + 1 ) 0 n keys_now )
  **  (IntArray.full grp n groups_now )
.

Definition sift_items_partial_solve_wit_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + ((((2 * root_2 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((2 * root_2 ) + 1 ) + 1 ) groups_now 0))
  **  (IntArray.missing_i grp (((2 * root_2 ) + 1 ) + 1 ) 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + ((((2 * root_2 ) + 1 ) + 1 ) * sizeof(INT)))) # Int  |-> (Znth (((2 * root_2 ) + 1 ) + 1 ) keys_now 0))
  **  (IntArray.missing_i key (((2 * root_2 ) + 1 ) + 1 ) 0 n keys_now )
  **  (IntArray.full grp n groups_now )
.

Definition sift_items_partial_solve_wit_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z)  (PreH1 : ((((2 * root_2 ) + 1 ) + 1 ) <= upper)) (PreH2 : (((2 * root_2 ) + 1 ) <= upper)) (PreH3 : (0 <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Z) (groups_now)) = n)) (PreH8 : (((@Zlength Z) (keys_now)) = n)) (PreH9 : (0 <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : (0 <= ((2 * root_2 ) + 1 ))) (PreH13 : (((2 * root_2 ) + 1 ) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH19 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  “ ((((2 * root_2 ) + 1 ) + 1 ) <= upper) ”
  &&  “ (((2 * root_2 ) + 1 ) <= upper) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= ((2 * root_2 ) + 1 )) ”
  &&  “ (((2 * root_2 ) + 1 ) <= INT_MAX) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
.

Definition sift_items_partial_solve_wit_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 groups_now 0))
  **  (IntArray.missing_i grp root_2 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_7 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 keys_now 0))
  **  (IntArray.missing_i key root_2 0 n keys_now )
  **  (IntArray.full grp n groups_now )
.

Definition sift_items_partial_solve_wit_8 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int  |-> (Znth child groups_now 0))
  **  (IntArray.missing_i grp child 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_9 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child keys_now 0))
  **  (IntArray.missing_i key child 0 n keys_now )
  **  (IntArray.full grp n groups_now )
.

Definition sift_items_partial_solve_wit_10 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z)  (PreH1 : (0 <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_now)) = n)) (PreH6 : (((@Zlength Z) (keys_now)) = n)) (PreH7 : (0 <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : (0 <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH13 : (ParallelPermutation groups keys groups_now keys_now )) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH17 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH18 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
.

Definition sift_items_partial_solve_wit_11 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 groups_now 0) <> (Znth child groups_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 groups_now 0))
  **  (IntArray.missing_i grp root_2 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_12 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n groups_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 keys_now 0) <> (Znth child keys_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 groups_now 0))
  **  (IntArray.missing_i grp root_2 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_13 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 groups_now 0) <> (Znth child groups_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int  |-> (Znth child groups_now 0))
  **  (IntArray.missing_i grp child 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_14 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 groups_now 0) <> (Znth child groups_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i grp root_2 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_15 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 keys_now 0) <> (Znth child keys_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int  |-> (Znth child groups_now 0))
  **  (IntArray.missing_i grp child 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_16 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n groups_now )
  **  (IntArray.full key n keys_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 keys_now 0) <> (Znth child keys_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i grp root_2 0 n groups_now )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_17 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n ((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)) )
  **  (IntArray.full key n keys_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 groups_now 0) <> (Znth child groups_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i grp child 0 n ((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)) )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_18 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n ((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)) )
  **  (IntArray.full key n keys_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 keys_now 0) <> (Znth child keys_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i grp child 0 n ((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)) )
  **  (IntArray.full key n keys_now )
.

Definition sift_items_partial_solve_wit_19 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
  **  (IntArray.full key n keys_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 groups_now 0) <> (Znth child groups_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 keys_now 0))
  **  (IntArray.missing_i key root_2 0 n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
.

Definition sift_items_partial_solve_wit_20 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
  **  (IntArray.full key n keys_now )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 keys_now 0) <> (Znth child keys_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int  |-> (Znth root_2 keys_now 0))
  **  (IntArray.missing_i key root_2 0 n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
.

Definition sift_items_partial_solve_wit_21 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 groups_now 0) <> (Znth child groups_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child keys_now 0))
  **  (IntArray.missing_i key child 0 n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
.

Definition sift_items_partial_solve_wit_22 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 groups_now 0) <> (Znth child groups_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key root_2 0 n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
.

Definition sift_items_partial_solve_wit_23 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 keys_now 0) <> (Znth child keys_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |-> (Znth child keys_now 0))
  **  (IntArray.missing_i key child 0 n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
.

Definition sift_items_partial_solve_wit_24 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 keys_now 0) <> (Znth child keys_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key root_2 0 n keys_now )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
.

Definition sift_items_partial_solve_wit_25 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 groups_now 0) <> (Znth child groups_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n ((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)) )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 groups_now 0) <> (Znth child groups_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key child 0 n ((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)) )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
.

Definition sift_items_partial_solve_wit_26 :=
forall (groups: (@list Z)) (keys: (@list Z)) (n: Z) (cap: Z) (grp: Z) (key: Z) (root: Z) (upper: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root_2: Z) (child: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) )) (PreH4 : ((Znth root_2 keys_now 0) <> (Znth child keys_now 0))) (PreH5 : (0 <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups_now)) = n)) (PreH10 : (((@Zlength Z) (keys_now)) = n)) (PreH11 : (0 <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : (0 <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child )) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 )) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 )) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1 ) )) (PreH21 : (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups)))) (PreH22 : (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys)))),
  (IntArray.full key n ((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)) )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
|--
  “ (retval <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (ItemLe4 (Znth root_2 groups_now 0) (Znth root_2 keys_now 0) (Znth child groups_now 0) (Znth child keys_now 0) ) ”
  &&  “ ((Znth root_2 keys_now 0) <> (Znth child keys_now 0)) ”
  &&  “ (0 <= upper) ”
  &&  “ (upper < n) ”
  &&  “ (n <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = n) ”
  &&  “ (((@Zlength Z) (keys_now)) = n) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= root_2) ”
  &&  “ (root_2 <= upper) ”
  &&  “ (0 <= child) ”
  &&  “ (child <= upper) ”
  &&  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2 ) ”
  &&  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now (upper + 1 ) ) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (groups_now)) = ((@sublist Z) ((upper + 1 )) (n) (groups))) ”
  &&  “ (((@sublist Z) ((upper + 1 )) (n) (keys_now)) = ((@sublist Z) ((upper + 1 )) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key child 0 n ((@replace_Znth Z) (root_2) ((Znth child keys_now 0)) (keys_now)) )
  **  (IntArray.full grp n ((@replace_Znth Z) (child) ((Znth root_2 groups_now 0)) (((@replace_Znth Z) (root_2) ((Znth child groups_now 0)) (groups_now)))) )
.

(*----- Function sort_items -----*)

Definition sort_items_safety_wit_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  “ (((cnt ÷ 2 ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((cnt ÷ 2 ) - 1 )) ”
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  “ (((cnt ÷ 2 ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((cnt ÷ 2 ) - 1 )) ”
).

Definition sort_items_safety_wit_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  “ (((cnt ÷ 2 ) - 1 ) <= INT_MAX) ”
.

Definition sort_items_safety_wit_1_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  “ ((INT_MIN) <= ((cnt ÷ 2 ) - 1 )) ”
.

Definition sort_items_safety_wit_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  “ ((cnt <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sort_items_safety_wit_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sort_items_safety_wit_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "root" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_items_safety_wit_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)) (PreH6 : (((@Zlength Z) (groups_now)) = cnt)) (PreH7 : (((@Zlength Z) (keys_now)) = cnt)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now )) (PreH11 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_items_safety_wit_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (root >= 0)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Z) (groups)) = cnt)) (PreH13 : (((@Zlength Z) (keys)) = cnt)) (PreH14 : (((@Zlength Z) (groups_now)) = cnt)) (PreH15 : (((@Zlength Z) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
|--
  “ ((root - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (root - 1 )) ”
.

Definition sort_items_safety_wit_7 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (root >= 0)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Z) (groups)) = cnt)) (PreH13 : (((@Zlength Z) (keys)) = cnt)) (PreH14 : (((@Zlength Z) (groups_now)) = cnt)) (PreH15 : (((@Zlength Z) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_items_safety_wit_8 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root >= 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ ((cnt - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt - 1 )) ”
.

Definition sort_items_safety_wit_9 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root >= 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_items_safety_wit_10 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "upper" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ ((cnt - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cnt - 1 )) ”
.

Definition sort_items_safety_wit_11 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "upper" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_items_safety_wit_12 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)) (PreH6 : (((@Zlength Z) (groups_now)) = cnt)) (PreH7 : (((@Zlength Z) (keys_now)) = cnt)) (PreH8 : ((-1) <= upper)) (PreH9 : (upper < cnt)) (PreH10 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_items_safety_wit_13 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_items_safety_wit_14 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full grp cnt groups_now )
  **  ((( &( "t" ) )) # Int  |-> (Znth 0 groups_now 0))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_items_safety_wit_15 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
  **  ((( &( "t" ) )) # Int  |-> (Znth 0 groups_now 0))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_items_safety_wit_16 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full key cnt keys_now )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
  **  ((( &( "t" ) )) # Int  |-> (Znth 0 keys_now 0))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_items_safety_wit_17 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)) (PreH6 : (((@Zlength Z) (groups_now)) = cnt)) (PreH7 : (((@Zlength Z) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1 ))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now )) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH12 : (ExtractionFrameItems groups_now keys_now upper )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
  **  ((( &( "t" ) )) # Int  |->_)
|--
  “ ((upper - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (upper - 1 )) ”
.

Definition sort_items_safety_wit_18 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)) (PreH6 : (((@Zlength Z) (groups_now)) = cnt)) (PreH7 : (((@Zlength Z) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1 ))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now )) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH12 : (ExtractionFrameItems groups_now keys_now upper )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
  **  ((( &( "t" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_items_safety_wit_19 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)) (PreH6 : (((@Zlength Z) (groups_now)) = cnt)) (PreH7 : (((@Zlength Z) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1 ))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now )) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH12 : (ExtractionFrameItems groups_now keys_now upper )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
  **  ((( &( "t" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_items_safety_wit_20 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after 0 (upper - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups)) = cnt)) (PreH12 : (((@Zlength Z) (keys)) = cnt)) (PreH13 : (((@Zlength Z) (groups_now)) = cnt)) (PreH14 : (((@Zlength Z) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1 ))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH19 : (ExtractionFrameItems groups_now keys_now upper )),
  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
|--
  “ ((upper - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (upper - 1 )) ”
.

Definition sort_items_safety_wit_21 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after 0 (upper - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups)) = cnt)) (PreH12 : (((@Zlength Z) (keys)) = cnt)) (PreH13 : (((@Zlength Z) (groups_now)) = cnt)) (PreH14 : (((@Zlength Z) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1 ))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH19 : (ExtractionFrameItems groups_now keys_now upper )),
  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_items_entail_wit_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  EX (groups_now: (@list Z))  (keys_now: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= ((cnt ÷ 2 ) - 1 )) ”
  &&  “ (((cnt ÷ 2 ) - 1 ) <= ((cnt ÷ 2 ) - 1 )) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapParentsFromItems groups_now keys_now (((cnt ÷ 2 ) - 1 ) + 1 ) (cnt - 1 ) ) ”
  &&  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  TT && emp 
|--
  “ (HeapParentsFromItems groups keys (((cnt ÷ 2 ) - 1 ) + 1 ) (cnt - 1 ) ) ”
  &&  “ (ParallelPermutation groups keys groups keys ) ”
  &&  “ ((-1) <= ((cnt ÷ 2 ) - 1 )) ”
  &&  emp
).

Definition sort_items_entail_wit_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  (HeapParentsFromItems groups keys (((cnt ÷ 2 ) - 1 ) + 1 ) (cnt - 1 ) )
.

Definition sort_items_entail_wit_1_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  (ParallelPermutation groups keys groups keys )
.

Definition sort_items_entail_wit_1_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  ((-1) <= ((cnt ÷ 2 ) - 1 ))
.

Definition sort_items_entail_wit_2 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (root >= 0)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Z) (groups)) = cnt)) (PreH13 : (((@Zlength Z) (keys)) = cnt)) (PreH14 : (((@Zlength Z) (groups_now)) = cnt)) (PreH15 : (((@Zlength Z) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = cnt) ”
  &&  “ ((-1) <= (root - 1 )) ”
  &&  “ ((root - 1 ) <= ((cnt ÷ 2 ) - 1 )) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapParentsFromItems groups_now_2 keys_now_2 ((root - 1 ) + 1 ) (cnt - 1 ) ) ”
  &&  (IntArray.full grp cnt groups_now_2 )
  **  (IntArray.full key cnt keys_now_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (root >= 0)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Z) (groups)) = cnt)) (PreH13 : (((@Zlength Z) (keys)) = cnt)) (PreH14 : (((@Zlength Z) (groups_now)) = cnt)) (PreH15 : (((@Zlength Z) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  TT && emp 
|--
  “ (HeapParentsFromItems groups_after keys_after ((root - 1 ) + 1 ) (cnt - 1 ) ) ”
  &&  “ (ParallelPermutation groups keys groups_after keys_after ) ”
  &&  emp
).

Definition sort_items_entail_wit_2_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (root >= 0)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Z) (groups)) = cnt)) (PreH13 : (((@Zlength Z) (keys)) = cnt)) (PreH14 : (((@Zlength Z) (groups_now)) = cnt)) (PreH15 : (((@Zlength Z) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  (HeapParentsFromItems groups_after keys_after ((root - 1 ) + 1 ) (cnt - 1 ) )
.

Definition sort_items_entail_wit_2_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((cnt - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (root >= 0)) (PreH9 : (0 <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Z) (groups)) = cnt)) (PreH13 : (((@Zlength Z) (keys)) = cnt)) (PreH14 : (((@Zlength Z) (groups_now)) = cnt)) (PreH15 : (((@Zlength Z) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now )) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  (ParallelPermutation groups keys groups_after keys_after )
.

Definition sort_items_entail_wit_3 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = cnt) ”
  &&  “ ((-1) <= (cnt - 1 )) ”
  &&  “ ((cnt - 1 ) < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now_2 keys_now_2 (cnt - 1 ) ) ”
  &&  (IntArray.full grp cnt groups_now_2 )
  **  (IntArray.full key cnt keys_now_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  TT && emp 
|--
  “ (HeapSortItemsState groups keys groups_now keys_now (cnt - 1 ) ) ”
  &&  emp
).

Definition sort_items_entail_wit_3_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root < 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  (HeapSortItemsState groups keys groups_now keys_now (cnt - 1 ) )
.

Definition sort_items_entail_wit_4 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full key cnt ((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))) )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
  **  ((( &( "t" ) )) # Int  |-> (Znth 0 keys_now 0))
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = cnt) ”
  &&  “ (1 <= upper) ”
  &&  “ (upper <= (cnt - 1 )) ”
  &&  “ (ParallelPermutation groups keys groups_now_2 keys_now_2 ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 0 (upper - 1 ) 0 ) ”
  &&  “ (ExtractionFrameItems groups_now_2 keys_now_2 upper ) ”
  &&  (IntArray.full grp cnt groups_now_2 )
  **  (IntArray.full key cnt keys_now_2 )
  **  ((( &( "t" ) )) # Int  |->_)
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  TT && emp 
|--
  “ (ExtractionFrameItems ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) ((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))) upper ) ”
  &&  “ (HeapOrderedExceptAtFromItems ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) ((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))) 0 (upper - 1 ) 0 ) ”
  &&  “ (ParallelPermutation groups keys ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) ((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))))) = cnt) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))))) = cnt) ”
  &&  emp
).

Definition sort_items_entail_wit_4_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (ExtractionFrameItems ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) ((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))) upper )
.

Definition sort_items_entail_wit_4_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (HeapOrderedExceptAtFromItems ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) ((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))) 0 (upper - 1 ) 0 )
.

Definition sort_items_entail_wit_4_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (ParallelPermutation groups keys ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) ((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))) )
.

Definition sort_items_entail_wit_4_split_goal_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (((@Zlength Z) (((@replace_Znth Z) (upper) ((Znth 0 keys_now 0)) (((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)))))) = cnt)
.

Definition sort_items_entail_wit_4_split_goal_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (((@Zlength Z) (((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))))) = cnt)
.

Definition sort_items_entail_wit_5 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after 0 (upper - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups)) = cnt)) (PreH12 : (((@Zlength Z) (keys)) = cnt)) (PreH13 : (((@Zlength Z) (groups_now)) = cnt)) (PreH14 : (((@Zlength Z) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1 ))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH19 : (ExtractionFrameItems groups_now keys_now upper )),
  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
|--
  EX (groups_now_2: (@list Z))  (keys_now_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now_2)) = cnt) ”
  &&  “ ((-1) <= (upper - 1 )) ”
  &&  “ ((upper - 1 ) < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now_2 keys_now_2 (upper - 1 ) ) ”
  &&  (IntArray.full grp cnt groups_now_2 )
  **  (IntArray.full key cnt keys_now_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after 0 (upper - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups)) = cnt)) (PreH12 : (((@Zlength Z) (keys)) = cnt)) (PreH13 : (((@Zlength Z) (groups_now)) = cnt)) (PreH14 : (((@Zlength Z) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1 ))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH19 : (ExtractionFrameItems groups_now keys_now upper )),
  TT && emp 
|--
  “ (HeapSortItemsState groups keys groups_after keys_after (upper - 1 ) ) ”
  &&  emp
).

Definition sort_items_entail_wit_5_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after )) (PreH4 : (HeapParentsFromItems groups_after keys_after 0 (upper - 1 ) )) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1 ) + 1 ) )) (PreH6 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (groups_now)))) (PreH7 : (((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_after)) = ((@sublist Z) (((upper - 1 ) + 1 )) (cnt) (keys_now)))) (PreH8 : (0 <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Z) (groups)) = cnt)) (PreH12 : (((@Zlength Z) (keys)) = cnt)) (PreH13 : (((@Zlength Z) (groups_now)) = cnt)) (PreH14 : (((@Zlength Z) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1 ))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now )) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH19 : (ExtractionFrameItems groups_now keys_now upper )),
  (HeapSortItemsState groups keys groups_after keys_after (upper - 1 ) )
.

Definition sort_items_return_wit_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper <= 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  EX (groups_after: (@list Z))  (keys_after: (@list Z)) ,
  “ (((@Zlength Z) (groups_after)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_after)) = cnt) ”
  &&  “ (ParallelPermutation groups keys groups_after keys_after ) ”
  &&  “ (ItemsIncreasing groups_after keys_after ) ”
  &&  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper <= 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  TT && emp 
|--
  “ (ItemsIncreasing groups_now keys_now ) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  emp
).

Definition sort_items_return_wit_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper <= 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (ItemsIncreasing groups_now keys_now )
.

Definition sort_items_return_wit_1_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper <= 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (ParallelPermutation groups keys groups_now keys_now )
.

Definition sort_items_partial_solve_wit_1_pure :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root >= 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1 ) + 1 ) ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1 ) root ) ”
  &&  “ (root <= (cnt - 1 )) ”
  &&  “ (0 <= (cnt - 1 )) ”
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= 0)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups)) = cnt)) (PreH10 : (((@Zlength Z) (keys)) = cnt)) (PreH11 : (((@Zlength Z) (groups_now)) = cnt)) (PreH12 : (((@Zlength Z) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now )) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= (cnt - 1 )) ”
  &&  “ (root <= (cnt - 1 )) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1 ) root ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1 ) + 1 ) ) ”
).

Definition sort_items_partial_solve_wit_1_pure_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= 0)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups)) = cnt)) (PreH10 : (((@Zlength Z) (keys)) = cnt)) (PreH11 : (((@Zlength Z) (groups_now)) = cnt)) (PreH12 : (((@Zlength Z) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now )) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= (cnt - 1 )) ”
.

Definition sort_items_partial_solve_wit_1_pure_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= 0)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups)) = cnt)) (PreH10 : (((@Zlength Z) (keys)) = cnt)) (PreH11 : (((@Zlength Z) (groups_now)) = cnt)) (PreH12 : (((@Zlength Z) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now )) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (root <= (cnt - 1 )) ”
.

Definition sort_items_partial_solve_wit_1_pure_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= 0)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups)) = cnt)) (PreH10 : (((@Zlength Z) (keys)) = cnt)) (PreH11 : (((@Zlength Z) (groups_now)) = cnt)) (PreH12 : (((@Zlength Z) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now )) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1 ) root ) ”
.

Definition sort_items_partial_solve_wit_1_pure_split_goal_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= 0)) (PreH6 : (0 <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Z) (groups)) = cnt)) (PreH10 : (((@Zlength Z) (keys)) = cnt)) (PreH11 : (((@Zlength Z) (groups_now)) = cnt)) (PreH12 : (((@Zlength Z) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now )) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "root" ) )) # Int  |-> root)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1 ) + 1 ) ) ”
.

Definition sort_items_partial_solve_wit_1_aux :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (root: Z)  (PreH1 : (root >= 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((cnt ÷ 2 ) - 1 ))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now )) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) )),
  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= (cnt - 1 )) ”
  &&  “ ((cnt - 1 ) < cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ (0 <= root) ”
  &&  “ (root <= (cnt - 1 )) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1 ) root ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1 ) + 1 ) ) ”
  &&  “ (root >= 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= root) ”
  &&  “ (root <= ((cnt ÷ 2 ) - 1 )) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapParentsFromItems groups_now keys_now (root + 1 ) (cnt - 1 ) ) ”
  &&  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
.

Definition sort_items_partial_solve_wit_1 := sort_items_partial_solve_wit_1_pure -> sort_items_partial_solve_wit_1_aux.

Definition sort_items_partial_solve_wit_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (upper > 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= upper) ”
  &&  “ (upper < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now keys_now upper ) ”
  &&  (((grp + (0 * sizeof(INT)))) # Int  |-> (Znth 0 groups_now 0))
  **  (IntArray.missing_i grp 0 0 cnt groups_now )
  **  (IntArray.full key cnt keys_now )
.

Definition sort_items_partial_solve_wit_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (upper > 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= upper) ”
  &&  “ (upper < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now keys_now upper ) ”
  &&  (((grp + (upper * sizeof(INT)))) # Int  |-> (Znth upper groups_now 0))
  **  (IntArray.missing_i grp upper 0 cnt groups_now )
  **  (IntArray.full key cnt keys_now )
.

Definition sort_items_partial_solve_wit_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (upper > 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= upper) ”
  &&  “ (upper < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now keys_now upper ) ”
  &&  (((grp + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i grp 0 0 cnt groups_now )
  **  (IntArray.full key cnt keys_now )
.

Definition sort_items_partial_solve_wit_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full grp cnt ((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)) )
  **  (IntArray.full key cnt keys_now )
|--
  “ (upper > 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= upper) ”
  &&  “ (upper < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now keys_now upper ) ”
  &&  (((grp + (upper * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i grp upper 0 cnt ((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)) )
  **  (IntArray.full key cnt keys_now )
.

Definition sort_items_partial_solve_wit_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
  **  (IntArray.full key cnt keys_now )
|--
  “ (upper > 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= upper) ”
  &&  “ (upper < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now keys_now upper ) ”
  &&  (((key + (0 * sizeof(INT)))) # Int  |-> (Znth 0 keys_now 0))
  **  (IntArray.missing_i key 0 0 cnt keys_now )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
.

Definition sort_items_partial_solve_wit_7 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full key cnt keys_now )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
|--
  “ (upper > 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= upper) ”
  &&  “ (upper < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now keys_now upper ) ”
  &&  (((key + (upper * sizeof(INT)))) # Int  |-> (Znth upper keys_now 0))
  **  (IntArray.missing_i key upper 0 cnt keys_now )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
.

Definition sort_items_partial_solve_wit_8 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full key cnt keys_now )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
|--
  “ (upper > 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= upper) ”
  &&  “ (upper < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now keys_now upper ) ”
  &&  (((key + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key 0 0 cnt keys_now )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
.

Definition sort_items_partial_solve_wit_9 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper > 0)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups)) = cnt)) (PreH6 : (((@Zlength Z) (keys)) = cnt)) (PreH7 : (((@Zlength Z) (groups_now)) = cnt)) (PreH8 : (((@Zlength Z) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper )),
  (IntArray.full key cnt ((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)) )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
|--
  “ (upper > 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ ((-1) <= upper) ”
  &&  “ (upper < cnt) ”
  &&  “ (HeapSortItemsState groups keys groups_now keys_now upper ) ”
  &&  (((key + (upper * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i key upper 0 cnt ((@replace_Znth Z) (0) ((Znth upper keys_now 0)) (keys_now)) )
  **  (IntArray.full grp cnt ((@replace_Znth Z) (upper) ((Znth 0 groups_now 0)) (((@replace_Znth Z) (0) ((Znth upper groups_now 0)) (groups_now)))) )
.

Definition sort_items_partial_solve_wit_10_pure :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)) (PreH6 : (((@Zlength Z) (groups_now)) = cnt)) (PreH7 : (((@Zlength Z) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1 ))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now )) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH12 : (ExtractionFrameItems groups_now keys_now upper )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
  **  ((( &( "t" ) )) # Int  |->_)
|--
  “ (ExtractionFrameItems groups_now keys_now ((upper - 1 ) + 1 ) ) ”
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (upper >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups)) = cnt)) (PreH9 : (((@Zlength Z) (keys)) = cnt)) (PreH10 : (((@Zlength Z) (groups_now)) = cnt)) (PreH11 : (((@Zlength Z) (keys_now)) = cnt)) (PreH12 : (1 <= upper)) (PreH13 : (upper <= (cnt - 1 ))) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH16 : (ExtractionFrameItems groups_now keys_now upper )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
  **  ((( &( "t" ) )) # Int  |->_)
|--
  “ (ExtractionFrameItems groups_now keys_now ((upper - 1 ) + 1 ) ) ”
).

Definition sort_items_partial_solve_wit_10_pure_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (upper <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (upper >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups)) = cnt)) (PreH9 : (((@Zlength Z) (keys)) = cnt)) (PreH10 : (((@Zlength Z) (groups_now)) = cnt)) (PreH11 : (((@Zlength Z) (keys_now)) = cnt)) (PreH12 : (1 <= upper)) (PreH13 : (upper <= (cnt - 1 ))) (PreH14 : (ParallelPermutation groups keys groups_now keys_now )) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH16 : (ExtractionFrameItems groups_now keys_now upper )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "upper" ) )) # Int  |-> upper)
  **  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
  **  ((( &( "t" ) )) # Int  |->_)
|--
  “ (ExtractionFrameItems groups_now keys_now ((upper - 1 ) + 1 ) ) ”
.

Definition sort_items_partial_solve_wit_10_aux :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_now: (@list Z)) (keys_now: (@list Z)) (upper: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)) (PreH6 : (((@Zlength Z) (groups_now)) = cnt)) (PreH7 : (((@Zlength Z) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1 ))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now )) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 )) (PreH12 : (ExtractionFrameItems groups_now keys_now upper )),
  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
|--
  “ (0 <= (upper - 1 )) ”
  &&  “ ((upper - 1 ) < cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (upper - 1 )) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now ((upper - 1 ) + 1 ) ) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (((@Zlength Z) (groups_now)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_now)) = cnt) ”
  &&  “ (1 <= upper) ”
  &&  “ (upper <= (cnt - 1 )) ”
  &&  “ (ParallelPermutation groups keys groups_now keys_now ) ”
  &&  “ (HeapOrderedExceptAtFromItems groups_now keys_now 0 (upper - 1 ) 0 ) ”
  &&  “ (ExtractionFrameItems groups_now keys_now upper ) ”
  &&  (IntArray.full grp cnt groups_now )
  **  (IntArray.full key cnt keys_now )
.

Definition sort_items_partial_solve_wit_10 := sort_items_partial_solve_wit_10_pure -> sort_items_partial_solve_wit_10_aux.

(*----- Function count_pairs -----*)

Definition count_pairs_safety_wit_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after )) (PreH4 : (ItemsIncreasing groups_after keys_after )) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups)) = cnt)) (PreH9 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "total" ) )) # Int64  |->_)
  **  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_pairs_safety_wit_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after )) (PreH4 : (ItemsIncreasing groups_after keys_after )) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups)) = cnt)) (PreH9 : (((@Zlength Z) (keys)) = cnt)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int64  |-> 0)
  **  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition count_pairs_safety_wit_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) = (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition count_pairs_safety_wit_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) = (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_pairs_safety_wit_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((j - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - i )) ”
.

Definition count_pairs_safety_wit_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |->_)
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((j - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - i )) ”
.

Definition count_pairs_safety_wit_7 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
).

Definition count_pairs_safety_wit_7_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
.

Definition count_pairs_safety_wit_7_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((INT64_MIN) <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
.

Definition count_pairs_safety_wit_8 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((((j - i ) * ((j - i ) - 1 ) ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition count_pairs_safety_wit_9 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (((j - i ) * ((j - i ) - 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((j - i ) * ((j - i ) - 1 ) )) ”
.

Definition count_pairs_safety_wit_10 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (((j - i ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((j - i ) - 1 )) ”
.

Definition count_pairs_safety_wit_11 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_pairs_safety_wit_12 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_pairs_safety_wit_13 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
).

Definition count_pairs_safety_wit_13_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
.

Definition count_pairs_safety_wit_13_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((INT64_MIN) <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
.

Definition count_pairs_safety_wit_14 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((((j - i ) * ((j - i ) - 1 ) ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition count_pairs_safety_wit_15 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (((j - i ) * ((j - i ) - 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((j - i ) * ((j - i ) - 1 ) )) ”
.

Definition count_pairs_safety_wit_16 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (((j - i ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((j - i ) - 1 )) ”
.

Definition count_pairs_safety_wit_17 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_pairs_safety_wit_18 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((( &( "g" ) )) # Int64  |-> (j - i ))
  **  (IntArray.full grp cnt groups_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_pairs_safety_wit_19 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q < j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ False ”
.

Definition count_pairs_safety_wit_20 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q < j)) (PreH19 : (q < cnt)) (PreH20 : (g = (j - i ))) (PreH21 : (0 <= total)) (PreH22 : (total <= 45000000000)) (PreH23 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH24 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH25 : (ValueRunBoundary groups_sorted i )) (PreH26 : (ValueRunBoundary groups_sorted j )) (PreH27 : (SameValueRange groups_sorted i j )) (PreH28 : (SameValueRange keys_sorted p q )) (PreH29 : (RangeRunBoundary keys_sorted i j p )) (PreH30 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ False ”
.

Definition count_pairs_safety_wit_21 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) = (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ ((q + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition count_pairs_safety_wit_22 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) = (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_pairs_safety_wit_23 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |->_)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((q - p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q - p )) ”
.

Definition count_pairs_safety_wit_24 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |->_)
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ ((q - p ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (q - p )) ”
.

Definition count_pairs_safety_wit_25 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
).

Definition count_pairs_safety_wit_25_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
.

Definition count_pairs_safety_wit_25_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((INT64_MIN) <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
.

Definition count_pairs_safety_wit_26 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ ((((q - p ) * ((q - p ) - 1 ) ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition count_pairs_safety_wit_27 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (((q - p ) * ((q - p ) - 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((q - p ) * ((q - p ) - 1 ) )) ”
.

Definition count_pairs_safety_wit_28 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (((q - p ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((q - p ) - 1 )) ”
.

Definition count_pairs_safety_wit_29 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_pairs_safety_wit_30 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_pairs_safety_wit_31 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
).

Definition count_pairs_safety_wit_31_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= INT64_MAX) ”
.

Definition count_pairs_safety_wit_31_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ ((INT64_MIN) <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
.

Definition count_pairs_safety_wit_32 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ ((((q - p ) * ((q - p ) - 1 ) ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition count_pairs_safety_wit_33 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ (((q - p ) * ((q - p ) - 1 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((q - p ) * ((q - p ) - 1 ) )) ”
.

Definition count_pairs_safety_wit_34 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ (((q - p ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((q - p ) - 1 )) ”
.

Definition count_pairs_safety_wit_35 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition count_pairs_safety_wit_36 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "same" ) )) # Int64  |-> (q - p ))
  **  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition count_pairs_entail_wit_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after )) (PreH4 : (ItemsIncreasing groups_after keys_after )) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups)) = cnt)) (PreH9 : (((@Zlength Z) (keys)) = cnt)),
  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
|--
  EX (groups_sorted: (@list Z))  (keys_sorted: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted)) = cnt) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= cnt) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted keys_sorted ) ”
  &&  “ (ItemsIncreasing groups_sorted keys_sorted ) ”
  &&  “ (PairCountPrefix groups_sorted keys_sorted 0 0 ) ”
  &&  “ (ValueRunBoundary groups_sorted 0 ) ”
  &&  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after )) (PreH4 : (ItemsIncreasing groups_after keys_after )) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups)) = cnt)) (PreH9 : (((@Zlength Z) (keys)) = cnt)),
  TT && emp 
|--
  “ (ValueRunBoundary groups_after 0 ) ”
  &&  “ (PairCountPrefix groups_after keys_after 0 0 ) ”
  &&  emp
).

Definition count_pairs_entail_wit_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after )) (PreH4 : (ItemsIncreasing groups_after keys_after )) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups)) = cnt)) (PreH9 : (((@Zlength Z) (keys)) = cnt)),
  (ValueRunBoundary groups_after 0 )
.

Definition count_pairs_entail_wit_1_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  (PreH1 : (((@Zlength Z) (groups_after)) = cnt)) (PreH2 : (((@Zlength Z) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after )) (PreH4 : (ItemsIncreasing groups_after keys_after )) (PreH5 : (0 <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Z) (groups)) = cnt)) (PreH9 : (((@Zlength Z) (keys)) = cnt)),
  (PairCountPrefix groups_after keys_after 0 0 )
.

Definition count_pairs_entail_wit_2 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (total: Z)  (PreH1 : (i < cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i <= cnt)) (PreH9 : (0 <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH14 : (ValueRunBoundary groups_sorted i )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < cnt) ”
  &&  “ (i <= i) ”
  &&  “ (i <= cnt) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 i total ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i ) ”
  &&  “ (SameValueRange groups_sorted_2 i i ) ”
  &&  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (total: Z)  (PreH1 : (i < cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i <= cnt)) (PreH9 : (0 <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH14 : (ValueRunBoundary groups_sorted i )),
  TT && emp 
|--
  “ (SameValueRange groups_sorted i i ) ”
  &&  emp
).

Definition count_pairs_entail_wit_2_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (total: Z)  (PreH1 : (i < cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i <= cnt)) (PreH9 : (0 <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH14 : (ValueRunBoundary groups_sorted i )),
  (SameValueRange groups_sorted i i )
.

Definition count_pairs_entail_wit_3 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) = (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < cnt) ”
  &&  “ (i <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= cnt) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 i total ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i ) ”
  &&  “ (SameValueRange groups_sorted_2 i (j + 1 ) ) ”
  &&  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) = (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  TT && emp 
|--
  “ (SameValueRange groups_sorted i (j + 1 ) ) ”
  &&  emp
).

Definition count_pairs_entail_wit_3_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) = (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (SameValueRange groups_sorted i (j + 1 ) )
.

Definition count_pairs_entail_wit_4_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= cnt) ”
  &&  “ (i <= i) ”
  &&  “ (i <= j) ”
  &&  “ ((j - i ) = (j - i )) ”
  &&  “ (0 <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
  &&  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j ) ”
  &&  “ (SameValueRange groups_sorted_2 i j ) ”
  &&  “ (RangeRunBoundary keys_sorted_2 i j i ) ”
  &&  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j i (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) ) ”
  &&  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  TT && emp 
|--
  “ (CountGroupPhase groups_sorted keys_sorted i j i (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) ) ”
  &&  “ (RangeRunBoundary keys_sorted i j i ) ”
  &&  “ (ValueRunBoundary groups_sorted j ) ”
  &&  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= 45000000000) ”
  &&  “ (0 <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
  &&  emp
).

Definition count_pairs_entail_wit_4_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  (CountGroupPhase groups_sorted keys_sorted i j i (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) )
.

Definition count_pairs_entail_wit_4_1_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  (RangeRunBoundary keys_sorted i j i )
.

Definition count_pairs_entail_wit_4_1_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  (ValueRunBoundary groups_sorted j )
.

Definition count_pairs_entail_wit_4_1_split_goal_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= 45000000000)
.

Definition count_pairs_entail_wit_4_1_split_goal_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  (0 <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ))
.

Definition count_pairs_entail_wit_4_2 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= cnt) ”
  &&  “ (i <= i) ”
  &&  “ (i <= j) ”
  &&  “ ((j - i ) = (j - i )) ”
  &&  “ (0 <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
  &&  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j ) ”
  &&  “ (SameValueRange groups_sorted_2 i j ) ”
  &&  “ (RangeRunBoundary keys_sorted_2 i j i ) ”
  &&  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j i (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) ) ”
  &&  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  TT && emp 
|--
  “ (CountGroupPhase groups_sorted keys_sorted i j i (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) ) ”
  &&  “ (RangeRunBoundary keys_sorted i j i ) ”
  &&  “ (ValueRunBoundary groups_sorted j ) ”
  &&  “ ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= 45000000000) ”
  &&  “ (0 <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) )) ”
  &&  “ (i < j) ”
  &&  emp
).

Definition count_pairs_entail_wit_4_2_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (CountGroupPhase groups_sorted keys_sorted i j i (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) )
.

Definition count_pairs_entail_wit_4_2_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (RangeRunBoundary keys_sorted i j i )
.

Definition count_pairs_entail_wit_4_2_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (ValueRunBoundary groups_sorted j )
.

Definition count_pairs_entail_wit_4_2_split_goal_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  ((total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ) <= 45000000000)
.

Definition count_pairs_entail_wit_4_2_split_goal_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (0 <= (total + (((j - i ) * ((j - i ) - 1 ) ) ÷ 2 ) ))
.

Definition count_pairs_entail_wit_4_2_split_goal_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : ((Znth j groups_sorted 0) <> (Znth i groups_sorted 0))) (PreH2 : (j < cnt)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : (0 <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (SameValueRange groups_sorted i j )),
  (i < j)
.

Definition count_pairs_entail_wit_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (g: Z) (total: Z)  (PreH1 : (p < j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p <= j)) (PreH12 : (g = (j - i ))) (PreH13 : (0 <= total)) (PreH14 : (total <= 45000000000)) (PreH15 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH16 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (ValueRunBoundary groups_sorted j )) (PreH19 : (SameValueRange groups_sorted i j )) (PreH20 : (RangeRunBoundary keys_sorted i j p )) (PreH21 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((( &( "q" ) )) # Int  |-> p)
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  (EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z))  (i_2: Z)  (j_2: Z)  (p_2: Z)  (q: Z)  (g_2: Z)  (total_2: Z) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < j_2) ”
  &&  “ (j_2 <= cnt) ”
  &&  “ (i_2 <= p_2) ”
  &&  “ (p_2 < j_2) ”
  &&  “ (p_2 <= q) ”
  &&  “ (q <= j_2) ”
  &&  “ (0 <= p_2) ”
  &&  “ (p_2 < cnt) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= cnt) ”
  &&  “ (q = j_2) ”
  &&  “ (g_2 = (j_2 - i_2 )) ”
  &&  “ (0 <= total_2) ”
  &&  “ (total_2 <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j_2 ) ”
  &&  “ (SameValueRange groups_sorted_2 i_2 j_2 ) ”
  &&  “ (SameValueRange keys_sorted_2 p_2 q ) ”
  &&  “ (RangeRunBoundary keys_sorted_2 i_2 j_2 p_2 ) ”
  &&  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_2 j_2 p_2 total_2 ) ”
  &&  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  ((( &( "p" ) )) # Int  |-> p_2)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "g" ) )) # Int64  |-> g_2)
  **  ((( &( "total" ) )) # Int64  |-> total_2)
  **  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 ))
  ||
  (EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z))  (i_3: Z)  (j_3: Z)  (p_3: Z)  (q_2: Z)  (g_3: Z)  (total_3: Z) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 < j_3) ”
  &&  “ (j_3 <= cnt) ”
  &&  “ (i_3 <= p_3) ”
  &&  “ (p_3 < j_3) ”
  &&  “ (p_3 <= q_2) ”
  &&  “ (q_2 <= j_3) ”
  &&  “ (0 <= p_3) ”
  &&  “ (p_3 < cnt) ”
  &&  “ (0 <= q_2) ”
  &&  “ (q_2 <= cnt) ”
  &&  “ (q_2 < j_3) ”
  &&  “ (q_2 < cnt) ”
  &&  “ (g_3 = (j_3 - i_3 )) ”
  &&  “ (0 <= total_3) ”
  &&  “ (total_3 <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i_3 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j_3 ) ”
  &&  “ (SameValueRange groups_sorted_2 i_3 j_3 ) ”
  &&  “ (SameValueRange keys_sorted_2 p_3 q_2 ) ”
  &&  “ (RangeRunBoundary keys_sorted_2 i_3 j_3 p_3 ) ”
  &&  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_3 j_3 p_3 total_3 ) ”
  &&  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i_3)
  **  ((( &( "j" ) )) # Int  |-> j_3)
  **  ((( &( "p" ) )) # Int  |-> p_3)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "g" ) )) # Int64  |-> g_3)
  **  ((( &( "total" ) )) # Int64  |-> total_3)
  **  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 ))
.

Definition count_pairs_entail_wit_6 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) = (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (IntArray.full key cnt keys_sorted )
  **  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "q" ) )) # Int  |-> (q + 1 ))
  **  ((( &( "g" ) )) # Int64  |-> g)
  **  ((( &( "total" ) )) # Int64  |-> total)
  **  (IntArray.full grp cnt groups_sorted )
|--
  (EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z))  (i_2: Z)  (j_2: Z)  (p_2: Z)  (q_2: Z)  (g_2: Z)  (total_2: Z) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < j_2) ”
  &&  “ (j_2 <= cnt) ”
  &&  “ (i_2 <= p_2) ”
  &&  “ (p_2 < j_2) ”
  &&  “ (p_2 <= q_2) ”
  &&  “ (q_2 <= j_2) ”
  &&  “ (0 <= p_2) ”
  &&  “ (p_2 < cnt) ”
  &&  “ (0 <= q_2) ”
  &&  “ (q_2 <= cnt) ”
  &&  “ (q_2 = j_2) ”
  &&  “ (g_2 = (j_2 - i_2 )) ”
  &&  “ (0 <= total_2) ”
  &&  “ (total_2 <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j_2 ) ”
  &&  “ (SameValueRange groups_sorted_2 i_2 j_2 ) ”
  &&  “ (SameValueRange keys_sorted_2 p_2 q_2 ) ”
  &&  “ (RangeRunBoundary keys_sorted_2 i_2 j_2 p_2 ) ”
  &&  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_2 j_2 p_2 total_2 ) ”
  &&  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  ((( &( "p" ) )) # Int  |-> p_2)
  **  ((( &( "q" ) )) # Int  |-> q_2)
  **  ((( &( "g" ) )) # Int64  |-> g_2)
  **  ((( &( "total" ) )) # Int64  |-> total_2)
  **  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 ))
  ||
  (EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z))  (i_3: Z)  (j_3: Z)  (p_3: Z)  (q_3: Z)  (g_3: Z)  (total_3: Z) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i_3) ”
  &&  “ (i_3 < j_3) ”
  &&  “ (j_3 <= cnt) ”
  &&  “ (i_3 <= p_3) ”
  &&  “ (p_3 < j_3) ”
  &&  “ (p_3 <= q_3) ”
  &&  “ (q_3 <= j_3) ”
  &&  “ (0 <= p_3) ”
  &&  “ (p_3 < cnt) ”
  &&  “ (0 <= q_3) ”
  &&  “ (q_3 <= cnt) ”
  &&  “ (q_3 < j_3) ”
  &&  “ (q_3 < cnt) ”
  &&  “ (g_3 = (j_3 - i_3 )) ”
  &&  “ (0 <= total_3) ”
  &&  “ (total_3 <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i_3 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j_3 ) ”
  &&  “ (SameValueRange groups_sorted_2 i_3 j_3 ) ”
  &&  “ (SameValueRange keys_sorted_2 p_3 q_3 ) ”
  &&  “ (RangeRunBoundary keys_sorted_2 i_3 j_3 p_3 ) ”
  &&  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_3 j_3 p_3 total_3 ) ”
  &&  ((( &( "grp" ) )) # Ptr  |-> grp)
  **  ((( &( "key" ) )) # Ptr  |-> key)
  **  ((( &( "cnt" ) )) # Int  |-> cnt)
  **  ((( &( "i" ) )) # Int  |-> i_3)
  **  ((( &( "j" ) )) # Int  |-> j_3)
  **  ((( &( "p" ) )) # Int  |-> p_3)
  **  ((( &( "q" ) )) # Int  |-> q_3)
  **  ((( &( "g" ) )) # Int64  |-> g_3)
  **  ((( &( "total" ) )) # Int64  |-> total_3)
  **  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 ))
.

Definition count_pairs_entail_wit_7_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= cnt) ”
  &&  “ (i <= q) ”
  &&  “ (q <= j) ”
  &&  “ (g = (j - i )) ”
  &&  “ (0 <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
  &&  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j ) ”
  &&  “ (SameValueRange groups_sorted_2 i j ) ”
  &&  “ (RangeRunBoundary keys_sorted_2 i j q ) ”
  &&  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j q (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) ) ”
  &&  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  TT && emp 
|--
  “ (CountGroupPhase groups_sorted keys_sorted i j j (total - (((j - p ) * ((j - p ) - 1 ) ) ÷ 2 ) ) ) ”
  &&  “ (RangeRunBoundary keys_sorted i j j ) ”
  &&  “ ((total - (((j - p ) * ((j - p ) - 1 ) ) ÷ 2 ) ) <= 45000000000) ”
  &&  “ (0 <= (total - (((j - p ) * ((j - p ) - 1 ) ) ÷ 2 ) )) ”
  &&  emp
).

Definition count_pairs_entail_wit_7_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (CountGroupPhase groups_sorted keys_sorted i j j (total - (((j - p ) * ((j - p ) - 1 ) ) ÷ 2 ) ) )
.

Definition count_pairs_entail_wit_7_1_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (RangeRunBoundary keys_sorted i j j )
.

Definition count_pairs_entail_wit_7_1_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((total - (((j - p ) * ((j - p ) - 1 ) ) ÷ 2 ) ) <= 45000000000)
.

Definition count_pairs_entail_wit_7_1_split_goal_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i ))) (PreH20 : (0 <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH24 : (ValueRunBoundary groups_sorted i )) (PreH25 : (ValueRunBoundary groups_sorted j )) (PreH26 : (SameValueRange groups_sorted i j )) (PreH27 : (SameValueRange keys_sorted p q )) (PreH28 : (RangeRunBoundary keys_sorted i j p )) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (0 <= (total - (((j - p ) * ((j - p ) - 1 ) ) ÷ 2 ) ))
.

Definition count_pairs_entail_wit_7_2 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (IntArray.full key cnt keys_sorted )
  **  (IntArray.full grp cnt groups_sorted )
|--
  EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= cnt) ”
  &&  “ (i <= q) ”
  &&  “ (q <= j) ”
  &&  “ (g = (j - i )) ”
  &&  “ (0 <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
  &&  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 i ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j ) ”
  &&  “ (SameValueRange groups_sorted_2 i j ) ”
  &&  “ (RangeRunBoundary keys_sorted_2 i j q ) ”
  &&  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j q (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) ) ”
  &&  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  TT && emp 
|--
  “ (CountGroupPhase groups_sorted keys_sorted i j q (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) ) ”
  &&  “ (RangeRunBoundary keys_sorted i j q ) ”
  &&  “ ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= 45000000000) ”
  &&  “ (0 <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) )) ”
  &&  emp
).

Definition count_pairs_entail_wit_7_2_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (CountGroupPhase groups_sorted keys_sorted i j q (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) )
.

Definition count_pairs_entail_wit_7_2_split_goal_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (RangeRunBoundary keys_sorted i j q )
.

Definition count_pairs_entail_wit_7_2_split_goal_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  ((total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ) <= 45000000000)
.

Definition count_pairs_entail_wit_7_2_split_goal_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : ((Znth q keys_sorted 0) <> (Znth p keys_sorted 0))) (PreH2 : (q < j)) (PreH3 : (0 <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH8 : (0 <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : (0 <= p)) (PreH16 : (p < cnt)) (PreH17 : (0 <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i ))) (PreH22 : (0 <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH26 : (ValueRunBoundary groups_sorted i )) (PreH27 : (ValueRunBoundary groups_sorted j )) (PreH28 : (SameValueRange groups_sorted i j )) (PreH29 : (SameValueRange keys_sorted p q )) (PreH30 : (RangeRunBoundary keys_sorted i j p )) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (0 <= (total - (((q - p ) * ((q - p ) - 1 ) ) ÷ 2 ) ))
.

Definition count_pairs_entail_wit_8 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (g: Z) (total: Z)  (PreH1 : (p >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p <= j)) (PreH12 : (g = (j - i ))) (PreH13 : (0 <= total)) (PreH14 : (total <= 45000000000)) (PreH15 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH16 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (ValueRunBoundary groups_sorted j )) (PreH19 : (SameValueRange groups_sorted i j )) (PreH20 : (RangeRunBoundary keys_sorted i j p )) (PreH21 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  EX (groups_sorted_2: (@list Z))  (keys_sorted_2: (@list Z)) ,
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted_2)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted_2)) = cnt) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= cnt) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2 ) ”
  &&  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 j total ) ”
  &&  “ (ValueRunBoundary groups_sorted_2 j ) ”
  &&  (IntArray.full grp cnt groups_sorted_2 )
  **  (IntArray.full key cnt keys_sorted_2 )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (g: Z) (total: Z)  (PreH1 : (p >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p <= j)) (PreH12 : (g = (j - i ))) (PreH13 : (0 <= total)) (PreH14 : (total <= 45000000000)) (PreH15 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH16 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (ValueRunBoundary groups_sorted j )) (PreH19 : (SameValueRange groups_sorted i j )) (PreH20 : (RangeRunBoundary keys_sorted i j p )) (PreH21 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  TT && emp 
|--
  “ (PairCountPrefix groups_sorted keys_sorted j total ) ”
  &&  emp
).

Definition count_pairs_entail_wit_8_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (g: Z) (total: Z)  (PreH1 : (p >= j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p <= j)) (PreH12 : (g = (j - i ))) (PreH13 : (0 <= total)) (PreH14 : (total <= 45000000000)) (PreH15 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH16 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH17 : (ValueRunBoundary groups_sorted i )) (PreH18 : (ValueRunBoundary groups_sorted j )) (PreH19 : (SameValueRange groups_sorted i j )) (PreH20 : (RangeRunBoundary keys_sorted i j p )) (PreH21 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (PairCountPrefix groups_sorted keys_sorted j total )
.

Definition count_pairs_return_wit_1 :=
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (total: Z)  (PreH1 : (i >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i <= cnt)) (PreH9 : (0 <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH14 : (ValueRunBoundary groups_sorted i )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  EX (groups_after: (@list Z))  (keys_after: (@list Z)) ,
  “ (((@Zlength Z) (groups_after)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_after)) = cnt) ”
  &&  “ (ParallelPermutation groups keys groups_after keys_after ) ”
  &&  “ (PairCountPrefix groups keys cnt total ) ”
  &&  (IntArray.full grp cnt groups_after )
  **  (IntArray.full key cnt keys_after )
) \/
(
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (total: Z)  (PreH1 : (i >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i <= cnt)) (PreH9 : (0 <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH14 : (ValueRunBoundary groups_sorted i )),
  TT && emp 
|--
  “ (PairCountPrefix groups keys cnt total ) ”
  &&  emp
).

Definition count_pairs_return_wit_1_split_goal_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (total: Z)  (PreH1 : (i >= cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i <= cnt)) (PreH9 : (0 <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH14 : (ValueRunBoundary groups_sorted i )),
  (PairCountPrefix groups keys cnt total )
.

Definition count_pairs_partial_solve_wit_1 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z)  (PreH1 : (0 <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Z) (groups)) = cnt)) (PreH5 : (((@Zlength Z) (keys)) = cnt)),
  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
|--
  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups)) = cnt) ”
  &&  “ (((@Zlength Z) (keys)) = cnt) ”
  &&  (IntArray.full grp cnt groups )
  **  (IntArray.full key cnt keys )
.

Definition count_pairs_partial_solve_wit_2 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j < cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (j < cnt) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < cnt) ”
  &&  “ (i <= j) ”
  &&  “ (j <= cnt) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted keys_sorted ) ”
  &&  “ (ItemsIncreasing groups_sorted keys_sorted ) ”
  &&  “ (PairCountPrefix groups_sorted keys_sorted i total ) ”
  &&  “ (ValueRunBoundary groups_sorted i ) ”
  &&  “ (SameValueRange groups_sorted i j ) ”
  &&  (((grp + (j * sizeof(INT)))) # Int  |-> (Znth j groups_sorted 0))
  **  (IntArray.missing_i grp j 0 cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
.

Definition count_pairs_partial_solve_wit_3 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (total: Z)  (PreH1 : (j < cnt)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : (0 <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total )) (PreH16 : (ValueRunBoundary groups_sorted i )) (PreH17 : (SameValueRange groups_sorted i j )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (j < cnt) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < cnt) ”
  &&  “ (i <= j) ”
  &&  “ (j <= cnt) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted keys_sorted ) ”
  &&  “ (ItemsIncreasing groups_sorted keys_sorted ) ”
  &&  “ (PairCountPrefix groups_sorted keys_sorted i total ) ”
  &&  “ (ValueRunBoundary groups_sorted i ) ”
  &&  “ (SameValueRange groups_sorted i j ) ”
  &&  (((grp + (i * sizeof(INT)))) # Int  |-> (Znth i groups_sorted 0))
  **  (IntArray.missing_i grp i 0 cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
.

Definition count_pairs_partial_solve_wit_4 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q < j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q < j)) (PreH19 : (q < cnt)) (PreH20 : (g = (j - i ))) (PreH21 : (0 <= total)) (PreH22 : (total <= 45000000000)) (PreH23 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH24 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH25 : (ValueRunBoundary groups_sorted i )) (PreH26 : (ValueRunBoundary groups_sorted j )) (PreH27 : (SameValueRange groups_sorted i j )) (PreH28 : (SameValueRange keys_sorted p q )) (PreH29 : (RangeRunBoundary keys_sorted i j p )) (PreH30 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (IntArray.full grp cnt groups_sorted )
  **  (IntArray.full key cnt keys_sorted )
|--
  “ (q < j) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= cnt) ”
  &&  “ (i <= p) ”
  &&  “ (p < j) ”
  &&  “ (p <= q) ”
  &&  “ (q <= j) ”
  &&  “ (0 <= p) ”
  &&  “ (p < cnt) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= cnt) ”
  &&  “ (q < j) ”
  &&  “ (q < cnt) ”
  &&  “ (g = (j - i )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted keys_sorted ) ”
  &&  “ (ItemsIncreasing groups_sorted keys_sorted ) ”
  &&  “ (ValueRunBoundary groups_sorted i ) ”
  &&  “ (ValueRunBoundary groups_sorted j ) ”
  &&  “ (SameValueRange groups_sorted i j ) ”
  &&  “ (SameValueRange keys_sorted p q ) ”
  &&  “ (RangeRunBoundary keys_sorted i j p ) ”
  &&  “ (CountGroupPhase groups_sorted keys_sorted i j p total ) ”
  &&  (((key + (q * sizeof(INT)))) # Int  |-> (Znth q keys_sorted 0))
  **  (IntArray.missing_i key q 0 cnt keys_sorted )
  **  (IntArray.full grp cnt groups_sorted )
.

Definition count_pairs_partial_solve_wit_5 :=
forall (groups: (@list Z)) (keys: (@list Z)) (cap: Z) (grp: Z) (key: Z) (cnt: Z) (groups_sorted: (@list Z)) (keys_sorted: (@list Z)) (i: Z) (j: Z) (p: Z) (q: Z) (g: Z) (total: Z)  (PreH1 : (q < j)) (PreH2 : (0 <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Z) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Z) (keys_sorted)) = cnt)) (PreH7 : (0 <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : (0 <= p)) (PreH15 : (p < cnt)) (PreH16 : (0 <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q < j)) (PreH19 : (q < cnt)) (PreH20 : (g = (j - i ))) (PreH21 : (0 <= total)) (PreH22 : (total <= 45000000000)) (PreH23 : (ParallelPermutation groups keys groups_sorted keys_sorted )) (PreH24 : (ItemsIncreasing groups_sorted keys_sorted )) (PreH25 : (ValueRunBoundary groups_sorted i )) (PreH26 : (ValueRunBoundary groups_sorted j )) (PreH27 : (SameValueRange groups_sorted i j )) (PreH28 : (SameValueRange keys_sorted p q )) (PreH29 : (RangeRunBoundary keys_sorted i j p )) (PreH30 : (CountGroupPhase groups_sorted keys_sorted i j p total )),
  (IntArray.full key cnt keys_sorted )
  **  (IntArray.full grp cnt groups_sorted )
|--
  “ (q < j) ”
  &&  “ (0 <= cnt) ”
  &&  “ (cnt <= cap) ”
  &&  “ (cap <= 300000) ”
  &&  “ (((@Zlength Z) (groups_sorted)) = cnt) ”
  &&  “ (((@Zlength Z) (keys_sorted)) = cnt) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= cnt) ”
  &&  “ (i <= p) ”
  &&  “ (p < j) ”
  &&  “ (p <= q) ”
  &&  “ (q <= j) ”
  &&  “ (0 <= p) ”
  &&  “ (p < cnt) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= cnt) ”
  &&  “ (q < j) ”
  &&  “ (q < cnt) ”
  &&  “ (g = (j - i )) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 45000000000) ”
  &&  “ (ParallelPermutation groups keys groups_sorted keys_sorted ) ”
  &&  “ (ItemsIncreasing groups_sorted keys_sorted ) ”
  &&  “ (ValueRunBoundary groups_sorted i ) ”
  &&  “ (ValueRunBoundary groups_sorted j ) ”
  &&  “ (SameValueRange groups_sorted i j ) ”
  &&  “ (SameValueRange keys_sorted p q ) ”
  &&  “ (RangeRunBoundary keys_sorted i j p ) ”
  &&  “ (CountGroupPhase groups_sorted keys_sorted i j p total ) ”
  &&  (((key + (p * sizeof(INT)))) # Int  |-> (Znth p keys_sorted 0))
  **  (IntArray.missing_i key p 0 cnt keys_sorted )
  **  (IntArray.full grp cnt groups_sorted )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_lines 0)) /\ ((Znth i x_lines 0) <= 1000000)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_lines 0)) /\ ((Znth i y_lines 0) <= 1000000)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((((0 <= ((@fst Z Z) ((Znth i people inhabitant)))) /\ (((@fst Z Z) ((Znth i people inhabitant))) <= 1000000)) /\ (0 <= ((@snd Z Z) ((Znth i people inhabitant))))) /\ (((@snd Z Z) ((Znth i people inhabitant))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people )) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < k)) -> (((Znth i person_x 0) = ((@fst Z Z) ((Znth i people inhabitant)))) /\ ((Znth i person_y 0) = ((@snd Z Z) ((Znth i people inhabitant))))))),
  ((( &( "nh" ) )) # Int  |->_)
  **  ((( &( "nv" ) )) # Int  |-> 0)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_lines 0)) /\ ((Znth i x_lines 0) <= 1000000)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_lines 0)) /\ ((Znth i y_lines 0) <= 1000000)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((((0 <= ((@fst Z Z) ((Znth i people inhabitant)))) /\ (((@fst Z Z) ((Znth i people inhabitant))) <= 1000000)) /\ (0 <= ((@snd Z Z) ((Znth i people inhabitant))))) /\ (((@snd Z Z) ((Znth i people inhabitant))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people )) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < k)) -> (((Znth i person_x 0) = ((@fst Z Z) ((Znth i people inhabitant)))) /\ ((Znth i person_y 0) = ((@snd Z Z) ((Znth i people inhabitant))))))),
  ((( &( "nv" ) )) # Int  |->_)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_lines 0)) /\ ((Znth i x_lines 0) <= 1000000)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_lines 0)) /\ ((Znth i y_lines 0) <= 1000000)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((((0 <= ((@fst Z Z) ((Znth i people inhabitant)))) /\ (((@fst Z Z) ((Znth i people inhabitant))) <= 1000000)) /\ (0 <= ((@snd Z Z) ((Znth i people inhabitant))))) /\ (((@snd Z Z) ((Znth i people inhabitant))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people )) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < k)) -> (((Znth i person_x 0) = ((@fst Z Z) ((Znth i people inhabitant)))) /\ ((Znth i person_y 0) = ((@snd Z Z) ((Znth i people inhabitant))))))),
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "nh" ) )) # Int  |-> 0)
  **  ((( &( "nv" ) )) # Int  |-> 0)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH2 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH3 : (p < k)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (2 <= m)) (PreH7 : (m <= 200000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 300000)) (PreH10 : (n = ((@Zlength Z) (x_lines)))) (PreH11 : (m = ((@Zlength Z) (y_lines)))) (PreH12 : (k = ((@Zlength (Z * Z)) (people)))) (PreH13 : (((@Zlength Z) (person_x)) = k)) (PreH14 : (((@Zlength Z) (person_y)) = k)) (PreH15 : (Pre x_lines y_lines people )) (PreH16 : (StreetCoordinateBounds x_lines )) (PreH17 : (StreetCoordinateBounds y_lines )) (PreH18 : (PeopleCoordinateBounds people )) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH20 : (0 <= p)) (PreH21 : (p <= k)) (PreH22 : (0 <= nv)) (PreH23 : (nv <= p)) (PreH24 : (0 <= nh)) (PreH25 : (nh <= p)) (PreH26 : (((@Zlength Z) (vg)) = nv)) (PreH27 : (((@Zlength Z) (vk)) = nv)) (PreH28 : (((@Zlength Z) (hg)) = nh)) (PreH29 : (((@Zlength Z) (hk)) = nh)) (PreH30 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH33 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH34 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH35 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |-> retval_2)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval >= 0)) (PreH2 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH3 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (0 <= p)) (PreH22 : (p <= k)) (PreH23 : (0 <= nv)) (PreH24 : (nv <= p)) (PreH25 : (0 <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg va_key nv k ((@replace_Znth Z) ((nv - nv )) ((Znth p person_x 0)) (vk_tail)) )
  **  (IntArray.full px k person_x )
  **  (IntArray.seg va_grp nv k ((@replace_Znth Z) ((nv - nv )) (retval) (vg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  ((( &( "sx" ) )) # Int  |-> retval_2)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((nv + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nv + 1 )) ”
.

Definition solver_safety_wit_6 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval >= 0)) (PreH2 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH3 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (0 <= p)) (PreH22 : (p <= k)) (PreH23 : (0 <= nv)) (PreH24 : (nv <= p)) (PreH25 : (0 <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg va_key nv k ((@replace_Znth Z) ((nv - nv )) ((Znth p person_x 0)) (vk_tail)) )
  **  (IntArray.full px k person_x )
  **  (IntArray.seg va_grp nv k ((@replace_Znth Z) ((nv - nv )) (retval) (vg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  ((( &( "sx" ) )) # Int  |-> retval_2)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_7 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval < 0)) (PreH2 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH3 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (0 <= p)) (PreH22 : (p <= k)) (PreH23 : (0 <= nv)) (PreH24 : (nv <= p)) (PreH25 : (0 <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |-> retval_2)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 >= 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg ha_key nh k ((@replace_Znth Z) ((nh - nh )) ((Znth p person_y 0)) (hk_tail)) )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg ha_grp nh k ((@replace_Znth Z) ((nh - nh )) (retval_2) (hg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |-> retval_2)
  **  (IntArray.full ys m y_lines )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
|--
  “ ((nh + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (nh + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 >= 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg ha_key nh k ((@replace_Znth Z) ((nh - nh )) ((Znth p person_y 0)) (hk_tail)) )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg ha_grp nh k ((@replace_Znth Z) ((nh - nh )) (retval_2) (hg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |-> retval_2)
  **  (IntArray.full ys m y_lines )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (0 <= sy)) (PreH36 : (vg_next = ((@app Z) (vg) (((@cons Z) (sy) ((@nil Z))))))) (PreH37 : (vk_next = ((@app Z) (vk) (((@cons Z) ((Znth p person_x 0)) ((@nil Z))))))) (PreH38 : (hg_next = hg)) (PreH39 : (hk_next = hk)) (PreH40 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH41 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (0 <= sy)) (PreH36 : (vg_next = ((@app Z) (vg) (((@cons Z) (sy) ((@nil Z))))))) (PreH37 : (vk_next = ((@app Z) (vk) (((@cons Z) ((Znth p person_x 0)) ((@nil Z))))))) (PreH38 : (hg_next = hg)) (PreH39 : (hk_next = hk)) (PreH40 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH41 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (sy < 0)) (PreH36 : (0 <= sx)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = ((@app Z) (hg) (((@cons Z) (sx) ((@nil Z))))))) (PreH40 : (hk_next = ((@app Z) (hk) (((@cons Z) ((Znth p person_y 0)) ((@nil Z))))))) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (sy < 0)) (PreH36 : (0 <= sx)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = ((@app Z) (hg) (((@cons Z) (sx) ((@nil Z))))))) (PreH40 : (hk_next = ((@app Z) (hk) (((@cons Z) ((Znth p person_y 0)) ((@nil Z))))))) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (sy < 0)) (PreH36 : (sx < 0)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = hg)) (PreH40 : (hk_next = hk)) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((p + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (p + 1 )) ”
.

Definition solver_safety_wit_15 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (sy < 0)) (PreH36 : (sx < 0)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = hg)) (PreH40 : (hk_next = hk)) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_16 :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z)) (retval_2: Z) (groups_after_2: (@list Z)) (keys_after_2: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Z) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2 )) (PreH4 : (PairCountPrefix hg hk nh retval_2 )) (PreH5 : (((@Zlength Z) (groups_after)) = nv)) (PreH6 : (((@Zlength Z) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after )) (PreH8 : (PairCountPrefix vg vk nv retval )) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Z) (x_lines)))) (PreH16 : (m = ((@Zlength Z) (y_lines)))) (PreH17 : (k = ((@Zlength (Z * Z)) (people)))) (PreH18 : (((@Zlength Z) (person_x)) = k)) (PreH19 : (((@Zlength Z) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people )) (PreH21 : (StreetCoordinateBounds x_lines )) (PreH22 : (StreetCoordinateBounds y_lines )) (PreH23 : (PeopleCoordinateBounds people )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full ha_grp nh groups_after_2 )
  **  (IntArray.full ha_key nh keys_after_2 )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((retval + retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (retval + retval_2 )) ”
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z)) (retval_2: Z) (groups_after_2: (@list Z)) (keys_after_2: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Z) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2 )) (PreH4 : (PairCountPrefix hg hk nh retval_2 )) (PreH5 : (((@Zlength Z) (groups_after)) = nv)) (PreH6 : (((@Zlength Z) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after )) (PreH8 : (PairCountPrefix vg vk nv retval )) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Z) (x_lines)))) (PreH16 : (m = ((@Zlength Z) (y_lines)))) (PreH17 : (k = ((@Zlength (Z * Z)) (people)))) (PreH18 : (((@Zlength Z) (person_x)) = k)) (PreH19 : (((@Zlength Z) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people )) (PreH21 : (StreetCoordinateBounds x_lines )) (PreH22 : (StreetCoordinateBounds y_lines )) (PreH23 : (PeopleCoordinateBounds people )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full ha_grp nh groups_after_2 )
  **  (IntArray.full ha_key nh keys_after_2 )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((retval + retval_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (retval + retval_2 )) ”
).

Definition solver_safety_wit_16_split_goal_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z)) (retval_2: Z) (groups_after_2: (@list Z)) (keys_after_2: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Z) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2 )) (PreH4 : (PairCountPrefix hg hk nh retval_2 )) (PreH5 : (((@Zlength Z) (groups_after)) = nv)) (PreH6 : (((@Zlength Z) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after )) (PreH8 : (PairCountPrefix vg vk nv retval )) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Z) (x_lines)))) (PreH16 : (m = ((@Zlength Z) (y_lines)))) (PreH17 : (k = ((@Zlength (Z * Z)) (people)))) (PreH18 : (((@Zlength Z) (person_x)) = k)) (PreH19 : (((@Zlength Z) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people )) (PreH21 : (StreetCoordinateBounds x_lines )) (PreH22 : (StreetCoordinateBounds y_lines )) (PreH23 : (PeopleCoordinateBounds people )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full ha_grp nh groups_after_2 )
  **  (IntArray.full ha_key nh keys_after_2 )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((retval + retval_2 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_16_split_goal_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z)) (retval_2: Z) (groups_after_2: (@list Z)) (keys_after_2: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Z) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2 )) (PreH4 : (PairCountPrefix hg hk nh retval_2 )) (PreH5 : (((@Zlength Z) (groups_after)) = nv)) (PreH6 : (((@Zlength Z) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after )) (PreH8 : (PairCountPrefix vg vk nv retval )) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Z) (x_lines)))) (PreH16 : (m = ((@Zlength Z) (y_lines)))) (PreH17 : (k = ((@Zlength (Z * Z)) (people)))) (PreH18 : (((@Zlength Z) (person_x)) = k)) (PreH19 : (((@Zlength Z) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people )) (PreH21 : (StreetCoordinateBounds x_lines )) (PreH22 : (StreetCoordinateBounds y_lines )) (PreH23 : (PeopleCoordinateBounds people )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full ha_grp nh groups_after_2 )
  **  (IntArray.full ha_key nh keys_after_2 )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((INT64_MIN) <= (retval + retval_2 )) ”
.

Definition solver_entail_wit_1 :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_lines 0)) /\ ((Znth i x_lines 0) <= 1000000)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_lines 0)) /\ ((Znth i y_lines 0) <= 1000000)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((((0 <= ((@fst Z Z) ((Znth i people inhabitant)))) /\ (((@fst Z Z) ((Znth i people inhabitant))) <= 1000000)) /\ (0 <= ((@snd Z Z) ((Znth i people inhabitant))))) /\ (((@snd Z Z) ((Znth i people inhabitant))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people )) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < k)) -> (((Znth i person_x 0) = ((@fst Z Z) ((Znth i people inhabitant)))) /\ ((Znth i person_y 0) = ((@snd Z Z) ((Znth i people inhabitant))))))),
  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )
|--
  EX (vg: (@list Z))  (vk: (@list Z))  (hg: (@list Z))  (hk: (@list Z))  (vg_tail: (@list Z))  (vk_tail: (@list Z))  (hg_tail: (@list Z))  (hk_tail: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength Z) (vg)) = 0) ”
  &&  “ (((@Zlength Z) (vk)) = 0) ”
  &&  “ (((@Zlength Z) (hg)) = 0) ”
  &&  “ (((@Zlength Z) (hk)) = 0) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - 0 )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - 0 )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - 0 )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - 0 )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people 0 vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people 0 vg vk hg hk ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp 0 vg )
  **  (IntArray.seg va_grp 0 k vg_tail )
  **  (IntArray.full va_key 0 vk )
  **  (IntArray.seg va_key 0 k vk_tail )
  **  (IntArray.full ha_grp 0 hg )
  **  (IntArray.seg ha_grp 0 k hg_tail )
  **  (IntArray.full ha_key 0 hk )
  **  (IntArray.seg ha_key 0 k hk_tail )
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i x_lines 0)) /\ ((Znth i x_lines 0) <= 1000000)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < m)) -> ((0 <= (Znth i y_lines 0)) /\ ((Znth i y_lines 0) <= 1000000)))) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < k)) -> ((((0 <= ((@fst Z Z) ((Znth i people inhabitant)))) /\ (((@fst Z Z) ((Znth i people inhabitant))) <= 1000000)) /\ (0 <= ((@snd Z Z) ((Znth i people inhabitant))))) /\ (((@snd Z Z) ((Znth i people inhabitant))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people )) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : forall (i : Z), (((0 <= i) /\ (i < k)) -> (((Znth i person_x 0) = ((@fst Z Z) ((Znth i people inhabitant)))) /\ ((Znth i person_y 0) = ((@snd Z Z) ((Znth i people inhabitant))))))),
  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )
|--
  EX (vg_tail: (@list Z))  (vk_tail: (@list Z))  (hg_tail: (@list Z))  (hk_tail: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - 0 )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - 0 )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - 0 )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - 0 )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people 0 (@nil Z) (@nil Z) (@nil Z) (@nil Z) ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people 0 (@nil Z) (@nil Z) (@nil Z) (@nil Z) ) ”
  &&  (IntArray.seg va_grp 0 k vg_tail )
  **  (IntArray.seg va_key 0 k vk_tail )
  **  (IntArray.seg ha_grp 0 k hg_tail )
  **  (IntArray.seg ha_key 0 k hk_tail )
).

Definition solver_entail_wit_2_1 :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval >= 0)) (PreH2 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH3 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (0 <= p)) (PreH22 : (p <= k)) (PreH23 : (0 <= nv)) (PreH24 : (nv <= p)) (PreH25 : (0 <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg va_key nv k ((@replace_Znth Z) ((nv - nv )) ((Znth p person_x 0)) (vk_tail)) )
  **  (IntArray.full px k person_x )
  **  (IntArray.seg va_grp nv k ((@replace_Znth Z) ((nv - nv )) (retval) (vg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  EX (vg_2: (@list Z))  (vk_2: (@list Z))  (hg_2: (@list Z))  (hk_2: (@list Z))  (vg_next: (@list Z))  (vk_next: (@list Z))  (hg_next: (@list Z))  (hk_next: (@list Z))  (vg_tail_2: (@list Z))  (vk_tail_2: (@list Z))  (hg_tail_2: (@list Z))  (hk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p < k) ”
  &&  “ (0 <= (nv + 1 )) ”
  &&  “ ((nv + 1 ) <= (p + 1 )) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= (p + 1 )) ”
  &&  “ (((@Zlength Z) (vg_next)) = (nv + 1 )) ”
  &&  “ (((@Zlength Z) (vk_next)) = (nv + 1 )) ”
  &&  “ (((@Zlength Z) (hg_next)) = nh) ”
  &&  “ (((@Zlength Z) (hk_next)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail_2)) = (k - (nv + 1 ) )) ”
  &&  “ (((@Zlength Z) (vk_tail_2)) = (k - (nv + 1 ) )) ”
  &&  “ (((@Zlength Z) (hg_tail_2)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail_2)) = (k - nh )) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (vg_next = ((@app Z) (vg_2) (((@cons Z) (retval) ((@nil Z)))))) ”
  &&  “ (vk_next = ((@app Z) (vk_2) (((@cons Z) ((Znth p person_x 0)) ((@nil Z)))))) ”
  &&  “ (hg_next = hg_2) ”
  &&  “ (hk_next = hk_2) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp (nv + 1 ) vg_next )
  **  (IntArray.seg va_grp (nv + 1 ) k vg_tail_2 )
  **  (IntArray.full va_key (nv + 1 ) vk_next )
  **  (IntArray.seg va_key (nv + 1 ) k vk_tail_2 )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail_2 )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail_2 )
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (va_grp: Z) (va_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval >= 0)) (PreH2 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH3 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (0 <= p)) (PreH22 : (p <= k)) (PreH23 : (0 <= nv)) (PreH24 : (nv <= p)) (PreH25 : (0 <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg va_key nv k ((@replace_Znth Z) ((nv - nv )) ((Znth p person_x 0)) (vk_tail)) )
  **  (IntArray.seg va_grp nv k ((@replace_Znth Z) ((nv - nv )) (retval) (vg_tail)) )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
|--
  EX (vg_2: (@list Z))  (vk_2: (@list Z))  (vg_tail_2: (@list Z))  (vk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p < k) ”
  &&  “ (0 <= (nv + 1 )) ”
  &&  “ ((nv + 1 ) <= (p + 1 )) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= (p + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (vg_2) (((@cons Z) (retval) ((@nil Z))))))) = (nv + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (vk_2) (((@cons Z) ((Znth p person_x 0)) ((@nil Z))))))) = (nv + 1 )) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail_2)) = (k - (nv + 1 ) )) ”
  &&  “ (((@Zlength Z) (vk_tail_2)) = (k - (nv + 1 ) )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg hk ) ”
  &&  “ (0 <= retval) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) ((@app Z) (vg_2) (((@cons Z) (retval) ((@nil Z))))) ((@app Z) (vk_2) (((@cons Z) ((Znth p person_x 0)) ((@nil Z))))) hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) ((@app Z) (vg_2) (((@cons Z) (retval) ((@nil Z))))) ((@app Z) (vk_2) (((@cons Z) ((Znth p person_x 0)) ((@nil Z))))) hg hk ) ”
  &&  (IntArray.full va_grp (nv + 1 ) ((@app Z) (vg_2) (((@cons Z) (retval) ((@nil Z))))) )
  **  (IntArray.seg va_grp (nv + 1 ) k vg_tail_2 )
  **  (IntArray.full va_key (nv + 1 ) ((@app Z) (vk_2) (((@cons Z) ((Znth p person_x 0)) ((@nil Z))))) )
  **  (IntArray.seg va_key (nv + 1 ) k vk_tail_2 )
).

Definition solver_entail_wit_2_2 :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 >= 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg ha_key nh k ((@replace_Znth Z) ((nh - nh )) ((Znth p person_y 0)) (hk_tail)) )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg ha_grp nh k ((@replace_Znth Z) ((nh - nh )) (retval_2) (hg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
|--
  EX (vg_2: (@list Z))  (vk_2: (@list Z))  (hg_2: (@list Z))  (hk_2: (@list Z))  (vg_next: (@list Z))  (vk_next: (@list Z))  (hg_next: (@list Z))  (hk_next: (@list Z))  (vg_tail_2: (@list Z))  (vk_tail_2: (@list Z))  (hg_tail_2: (@list Z))  (hk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p < k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= (p + 1 )) ”
  &&  “ (0 <= (nh + 1 )) ”
  &&  “ ((nh + 1 ) <= (p + 1 )) ”
  &&  “ (((@Zlength Z) (vg_next)) = nv) ”
  &&  “ (((@Zlength Z) (vk_next)) = nv) ”
  &&  “ (((@Zlength Z) (hg_next)) = (nh + 1 )) ”
  &&  “ (((@Zlength Z) (hk_next)) = (nh + 1 )) ”
  &&  “ (((@Zlength Z) (vg_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail_2)) = (k - (nh + 1 ) )) ”
  &&  “ (((@Zlength Z) (hk_tail_2)) = (k - (nh + 1 ) )) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (retval < 0) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (vg_next = vg_2) ”
  &&  “ (vk_next = vk_2) ”
  &&  “ (hg_next = ((@app Z) (hg_2) (((@cons Z) (retval_2) ((@nil Z)))))) ”
  &&  “ (hk_next = ((@app Z) (hk_2) (((@cons Z) ((Znth p person_y 0)) ((@nil Z)))))) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail_2 )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail_2 )
  **  (IntArray.full ha_grp (nh + 1 ) hg_next )
  **  (IntArray.seg ha_grp (nh + 1 ) k hg_tail_2 )
  **  (IntArray.full ha_key (nh + 1 ) hk_next )
  **  (IntArray.seg ha_key (nh + 1 ) k hk_tail_2 )
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 >= 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg ha_key nh k ((@replace_Znth Z) ((nh - nh )) ((Znth p person_y 0)) (hk_tail)) )
  **  (IntArray.seg ha_grp nh k ((@replace_Znth Z) ((nh - nh )) (retval_2) (hg_tail)) )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
|--
  EX (hg_2: (@list Z))  (hk_2: (@list Z))  (hg_tail_2: (@list Z))  (hk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p < k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= (p + 1 )) ”
  &&  “ (0 <= (nh + 1 )) ”
  &&  “ ((nh + 1 ) <= (p + 1 )) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (((@app Z) (hg_2) (((@cons Z) (retval_2) ((@nil Z))))))) = (nh + 1 )) ”
  &&  “ (((@Zlength Z) (((@app Z) (hk_2) (((@cons Z) ((Znth p person_y 0)) ((@nil Z))))))) = (nh + 1 )) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail_2)) = (k - (nh + 1 ) )) ”
  &&  “ (((@Zlength Z) (hk_tail_2)) = (k - (nh + 1 ) )) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg_2 hk_2 ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg_2 hk_2 ) ”
  &&  “ (retval < 0) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg vk ((@app Z) (hg_2) (((@cons Z) (retval_2) ((@nil Z))))) ((@app Z) (hk_2) (((@cons Z) ((Znth p person_y 0)) ((@nil Z))))) ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg vk ((@app Z) (hg_2) (((@cons Z) (retval_2) ((@nil Z))))) ((@app Z) (hk_2) (((@cons Z) ((Znth p person_y 0)) ((@nil Z))))) ) ”
  &&  (IntArray.full ha_grp (nh + 1 ) ((@app Z) (hg_2) (((@cons Z) (retval_2) ((@nil Z))))) )
  **  (IntArray.seg ha_grp (nh + 1 ) k hg_tail_2 )
  **  (IntArray.full ha_key (nh + 1 ) ((@app Z) (hk_2) (((@cons Z) ((Znth p person_y 0)) ((@nil Z))))) )
  **  (IntArray.seg ha_key (nh + 1 ) k hk_tail_2 )
).

Definition solver_entail_wit_2_3 :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 < 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  EX (vg_2: (@list Z))  (vk_2: (@list Z))  (hg_2: (@list Z))  (hk_2: (@list Z))  (vg_next: (@list Z))  (vk_next: (@list Z))  (hg_next: (@list Z))  (hk_next: (@list Z))  (vg_tail_2: (@list Z))  (vk_tail_2: (@list Z))  (hg_tail_2: (@list Z))  (hk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p < k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= (p + 1 )) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= (p + 1 )) ”
  &&  “ (((@Zlength Z) (vg_next)) = nv) ”
  &&  “ (((@Zlength Z) (vk_next)) = nv) ”
  &&  “ (((@Zlength Z) (hg_next)) = nh) ”
  &&  “ (((@Zlength Z) (hk_next)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail_2)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail_2)) = (k - nh )) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (retval < 0) ”
  &&  “ (retval_2 < 0) ”
  &&  “ (vg_next = vg_2) ”
  &&  “ (vk_next = vk_2) ”
  &&  “ (hg_next = hg_2) ”
  &&  “ (hk_next = hk_2) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail_2 )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail_2 )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail_2 )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail_2 )
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 < 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  TT && emp 
|--
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg vk hg hk ) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg vk hg hk ) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 < 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg vk hg hk )
.

Definition solver_entail_wit_2_3_split_goal_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 < 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg vk hg hk )
.

Definition solver_entail_wit_3_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (0 <= sy)) (PreH36 : (vg_next = ((@app Z) (vg) (((@cons Z) (sy) ((@nil Z))))))) (PreH37 : (vk_next = ((@app Z) (vk) (((@cons Z) ((Znth p person_x 0)) ((@nil Z))))))) (PreH38 : (hg_next = hg)) (PreH39 : (hk_next = hk)) (PreH40 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH41 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  EX (vg_2: (@list Z))  (vk_2: (@list Z))  (hg_2: (@list Z))  (hk_2: (@list Z))  (vg_tail_2: (@list Z))  (vk_tail_2: (@list Z))  (hg_tail_2: (@list Z))  (hk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= (p + 1 )) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= (p + 1 )) ”
  &&  “ (((@Zlength Z) (vg_2)) = nv) ”
  &&  “ (((@Zlength Z) (vk_2)) = nv) ”
  &&  “ (((@Zlength Z) (hg_2)) = nh) ”
  &&  “ (((@Zlength Z) (hk_2)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail_2)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail_2)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_2 vk_2 hg_2 hk_2 ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_2 )
  **  (IntArray.seg va_grp nv k vg_tail_2 )
  **  (IntArray.full va_key nv vk_2 )
  **  (IntArray.seg va_key nv k vk_tail_2 )
  **  (IntArray.full ha_grp nh hg_2 )
  **  (IntArray.seg ha_grp nh k hg_tail_2 )
  **  (IntArray.full ha_key nh hk_2 )
  **  (IntArray.seg ha_key nh k hk_tail_2 )
.

Definition solver_entail_wit_3_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (sy < 0)) (PreH36 : (0 <= sx)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = ((@app Z) (hg) (((@cons Z) (sx) ((@nil Z))))))) (PreH40 : (hk_next = ((@app Z) (hk) (((@cons Z) ((Znth p person_y 0)) ((@nil Z))))))) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  EX (vg_2: (@list Z))  (vk_2: (@list Z))  (hg_2: (@list Z))  (hk_2: (@list Z))  (vg_tail_2: (@list Z))  (vk_tail_2: (@list Z))  (hg_tail_2: (@list Z))  (hk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= (p + 1 )) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= (p + 1 )) ”
  &&  “ (((@Zlength Z) (vg_2)) = nv) ”
  &&  “ (((@Zlength Z) (vk_2)) = nv) ”
  &&  “ (((@Zlength Z) (hg_2)) = nh) ”
  &&  “ (((@Zlength Z) (hk_2)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail_2)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail_2)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_2 vk_2 hg_2 hk_2 ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_2 )
  **  (IntArray.seg va_grp nv k vg_tail_2 )
  **  (IntArray.full va_key nv vk_2 )
  **  (IntArray.seg va_key nv k vk_tail_2 )
  **  (IntArray.full ha_grp nh hg_2 )
  **  (IntArray.seg ha_grp nh k hg_tail_2 )
  **  (IntArray.full ha_key nh hk_2 )
  **  (IntArray.seg ha_key nh k hk_tail_2 )
.

Definition solver_entail_wit_3_3 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_next: (@list Z)) (vk_next: (@list Z)) (hg_next: (@list Z)) (hk_next: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (sy: Z) (sx: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (0 <= p)) (PreH18 : (p < k)) (PreH19 : (0 <= nv)) (PreH20 : (nv <= (p + 1 ))) (PreH21 : (0 <= nh)) (PreH22 : (nh <= (p + 1 ))) (PreH23 : (((@Zlength Z) (vg_next)) = nv)) (PreH24 : (((@Zlength Z) (vk_next)) = nv)) (PreH25 : (((@Zlength Z) (hg_next)) = nh)) (PreH26 : (((@Zlength Z) (hk_next)) = nh)) (PreH27 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH28 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH30 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH31 : (StripIndex y_lines (Znth p person_y 0) sy )) (PreH32 : (StripIndex x_lines (Znth p person_x 0) sx )) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )) (PreH35 : (sy < 0)) (PreH36 : (sx < 0)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = hg)) (PreH40 : (hk_next = hk)) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_next vk_next hg_next hk_next )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_next )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk_next )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg_next )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk_next )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  EX (vg_2: (@list Z))  (vk_2: (@list Z))  (hg_2: (@list Z))  (hk_2: (@list Z))  (vg_tail_2: (@list Z))  (vk_tail_2: (@list Z))  (hg_tail_2: (@list Z))  (hk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= (p + 1 )) ”
  &&  “ ((p + 1 ) <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= (p + 1 )) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= (p + 1 )) ”
  &&  “ (((@Zlength Z) (vg_2)) = nv) ”
  &&  “ (((@Zlength Z) (vk_2)) = nv) ”
  &&  “ (((@Zlength Z) (hg_2)) = nh) ”
  &&  “ (((@Zlength Z) (hk_2)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail_2)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail_2)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people (p + 1 ) vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1 ) vg_2 vk_2 hg_2 hk_2 ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_2 )
  **  (IntArray.seg va_grp nv k vg_tail_2 )
  **  (IntArray.full va_key nv vk_2 )
  **  (IntArray.seg va_key nv k vk_tail_2 )
  **  (IntArray.full ha_grp nh hg_2 )
  **  (IntArray.seg ha_grp nh k hg_tail_2 )
  **  (IntArray.full ha_key nh hk_2 )
  **  (IntArray.seg ha_key nh k hk_tail_2 )
.

Definition solver_entail_wit_4 :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (p >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Z) (x_lines)))) (PreH9 : (m = ((@Zlength Z) (y_lines)))) (PreH10 : (k = ((@Zlength (Z * Z)) (people)))) (PreH11 : (((@Zlength Z) (person_x)) = k)) (PreH12 : (((@Zlength Z) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people )) (PreH14 : (StreetCoordinateBounds x_lines )) (PreH15 : (StreetCoordinateBounds y_lines )) (PreH16 : (PeopleCoordinateBounds people )) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH18 : (0 <= p)) (PreH19 : (p <= k)) (PreH20 : (0 <= nv)) (PreH21 : (nv <= p)) (PreH22 : (0 <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Z) (vg)) = nv)) (PreH25 : (((@Zlength Z) (vk)) = nv)) (PreH26 : (((@Zlength Z) (hg)) = nh)) (PreH27 : (((@Zlength Z) (hk)) = nh)) (PreH28 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH31 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  EX (vg_2: (@list Z))  (vk_2: (@list Z))  (hg_2: (@list Z))  (hk_2: (@list Z))  (vg_tail_2: (@list Z))  (vk_tail_2: (@list Z))  (hg_tail_2: (@list Z))  (hk_tail_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (((@Zlength Z) (vg_2)) = nv) ”
  &&  “ (((@Zlength Z) (vk_2)) = nv) ”
  &&  “ (((@Zlength Z) (hg_2)) = nh) ”
  &&  “ (((@Zlength Z) (hk_2)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail_2)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail_2)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail_2)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people k vg_2 vk_2 hg_2 hk_2 ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people k vg_2 vk_2 hg_2 hk_2 ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg_2 )
  **  (IntArray.seg va_grp nv k vg_tail_2 )
  **  (IntArray.full va_key nv vk_2 )
  **  (IntArray.seg va_key nv k vk_tail_2 )
  **  (IntArray.full ha_grp nh hg_2 )
  **  (IntArray.seg ha_grp nh k hg_tail_2 )
  **  (IntArray.full ha_key nh hk_2 )
  **  (IntArray.seg ha_key nh k hk_tail_2 )
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (p >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Z) (x_lines)))) (PreH9 : (m = ((@Zlength Z) (y_lines)))) (PreH10 : (k = ((@Zlength (Z * Z)) (people)))) (PreH11 : (((@Zlength Z) (person_x)) = k)) (PreH12 : (((@Zlength Z) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people )) (PreH14 : (StreetCoordinateBounds x_lines )) (PreH15 : (StreetCoordinateBounds y_lines )) (PreH16 : (PeopleCoordinateBounds people )) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH18 : (0 <= p)) (PreH19 : (p <= k)) (PreH20 : (0 <= nv)) (PreH21 : (nv <= p)) (PreH22 : (0 <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Z) (vg)) = nv)) (PreH25 : (((@Zlength Z) (vk)) = nv)) (PreH26 : (((@Zlength Z) (hg)) = nh)) (PreH27 : (((@Zlength Z) (hk)) = nh)) (PreH28 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH31 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  TT && emp 
|--
  “ (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk ) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people k vg vk hg hk ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (p >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Z) (x_lines)))) (PreH9 : (m = ((@Zlength Z) (y_lines)))) (PreH10 : (k = ((@Zlength (Z * Z)) (people)))) (PreH11 : (((@Zlength Z) (person_x)) = k)) (PreH12 : (((@Zlength Z) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people )) (PreH14 : (StreetCoordinateBounds x_lines )) (PreH15 : (StreetCoordinateBounds y_lines )) (PreH16 : (PeopleCoordinateBounds people )) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH18 : (0 <= p)) (PreH19 : (p <= k)) (PreH20 : (0 <= nv)) (PreH21 : (nv <= p)) (PreH22 : (0 <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Z) (vg)) = nv)) (PreH25 : (((@Zlength Z) (vk)) = nv)) (PreH26 : (((@Zlength Z) (hg)) = nh)) (PreH27 : (((@Zlength Z) (hk)) = nh)) (PreH28 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH31 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (p >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Z) (x_lines)))) (PreH9 : (m = ((@Zlength Z) (y_lines)))) (PreH10 : (k = ((@Zlength (Z * Z)) (people)))) (PreH11 : (((@Zlength Z) (person_x)) = k)) (PreH12 : (((@Zlength Z) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people )) (PreH14 : (StreetCoordinateBounds x_lines )) (PreH15 : (StreetCoordinateBounds y_lines )) (PreH16 : (PeopleCoordinateBounds people )) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH18 : (0 <= p)) (PreH19 : (p <= k)) (PreH20 : (0 <= nv)) (PreH21 : (nv <= p)) (PreH22 : (0 <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Z) (vg)) = nv)) (PreH25 : (((@Zlength Z) (vk)) = nv)) (PreH26 : (((@Zlength Z) (hg)) = nh)) (PreH27 : (((@Zlength Z) (hk)) = nh)) (PreH28 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH31 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )
.

Definition solver_return_wit_1 :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z)) (retval_2: Z) (groups_after_2: (@list Z)) (keys_after_2: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Z) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2 )) (PreH4 : (PairCountPrefix hg hk nh retval_2 )) (PreH5 : (((@Zlength Z) (groups_after)) = nv)) (PreH6 : (((@Zlength Z) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after )) (PreH8 : (PairCountPrefix vg vk nv retval )) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Z) (x_lines)))) (PreH16 : (m = ((@Zlength Z) (y_lines)))) (PreH17 : (k = ((@Zlength (Z * Z)) (people)))) (PreH18 : (((@Zlength Z) (person_x)) = k)) (PreH19 : (((@Zlength Z) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people )) (PreH21 : (StreetCoordinateBounds x_lines )) (PreH22 : (StreetCoordinateBounds y_lines )) (PreH23 : (PeopleCoordinateBounds people )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full ha_grp nh groups_after_2 )
  **  (IntArray.full ha_key nh keys_after_2 )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (Spec x_lines y_lines people (retval + retval_2 ) ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z)) (retval_2: Z) (groups_after_2: (@list Z)) (keys_after_2: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Z) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2 )) (PreH4 : (PairCountPrefix hg hk nh retval_2 )) (PreH5 : (((@Zlength Z) (groups_after)) = nv)) (PreH6 : (((@Zlength Z) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after )) (PreH8 : (PairCountPrefix vg vk nv retval )) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Z) (x_lines)))) (PreH16 : (m = ((@Zlength Z) (y_lines)))) (PreH17 : (k = ((@Zlength (Z * Z)) (people)))) (PreH18 : (((@Zlength Z) (person_x)) = k)) (PreH19 : (((@Zlength Z) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people )) (PreH21 : (StreetCoordinateBounds x_lines )) (PreH22 : (StreetCoordinateBounds y_lines )) (PreH23 : (PeopleCoordinateBounds people )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full ha_grp nh groups_after_2 )
  **  (IntArray.full ha_key nh keys_after_2 )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (Spec x_lines y_lines people (retval + retval_2 ) ) ”
  &&  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )
).

Definition solver_return_wit_1_split_goal_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z)) (retval_2: Z) (groups_after_2: (@list Z)) (keys_after_2: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Z) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2 )) (PreH4 : (PairCountPrefix hg hk nh retval_2 )) (PreH5 : (((@Zlength Z) (groups_after)) = nv)) (PreH6 : (((@Zlength Z) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after )) (PreH8 : (PairCountPrefix vg vk nv retval )) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Z) (x_lines)))) (PreH16 : (m = ((@Zlength Z) (y_lines)))) (PreH17 : (k = ((@Zlength (Z * Z)) (people)))) (PreH18 : (((@Zlength Z) (person_x)) = k)) (PreH19 : (((@Zlength Z) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people )) (PreH21 : (StreetCoordinateBounds x_lines )) (PreH22 : (StreetCoordinateBounds y_lines )) (PreH23 : (PeopleCoordinateBounds people )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full ha_grp nh groups_after_2 )
  **  (IntArray.full ha_key nh keys_after_2 )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (Spec x_lines y_lines people (retval + retval_2 ) ) ”
.

Definition solver_return_wit_1_split_goal_spatial :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (n: Z) (m: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z)) (retval_2: Z) (groups_after_2: (@list Z)) (keys_after_2: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Z) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2 )) (PreH4 : (PairCountPrefix hg hk nh retval_2 )) (PreH5 : (((@Zlength Z) (groups_after)) = nv)) (PreH6 : (((@Zlength Z) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after )) (PreH8 : (PairCountPrefix vg vk nv retval )) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Z) (x_lines)))) (PreH16 : (m = ((@Zlength Z) (y_lines)))) (PreH17 : (k = ((@Zlength (Z * Z)) (people)))) (PreH18 : (((@Zlength Z) (person_x)) = k)) (PreH19 : (((@Zlength Z) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people )) (PreH21 : (StreetCoordinateBounds x_lines )) (PreH22 : (StreetCoordinateBounds y_lines )) (PreH23 : (PeopleCoordinateBounds people )) (PreH24 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full ha_grp nh groups_after_2 )
  **  (IntArray.full ha_key nh keys_after_2 )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  (IntArray.full_shape va_grp k )
  **  (IntArray.full_shape va_key k )
  **  (IntArray.full_shape ha_grp k )
  **  (IntArray.full_shape ha_key k )
.

Definition solver_partial_solve_wit_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (p < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Z) (x_lines)))) (PreH9 : (m = ((@Zlength Z) (y_lines)))) (PreH10 : (k = ((@Zlength (Z * Z)) (people)))) (PreH11 : (((@Zlength Z) (person_x)) = k)) (PreH12 : (((@Zlength Z) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people )) (PreH14 : (StreetCoordinateBounds x_lines )) (PreH15 : (StreetCoordinateBounds y_lines )) (PreH16 : (PeopleCoordinateBounds people )) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH18 : (0 <= p)) (PreH19 : (p <= k)) (PreH20 : (0 <= nv)) (PreH21 : (nv <= p)) (PreH22 : (0 <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Z) (vg)) = nv)) (PreH25 : (((@Zlength Z) (vk)) = nv)) (PreH26 : (((@Zlength Z) (hg)) = nh)) (PreH27 : (((@Zlength Z) (hk)) = nh)) (PreH28 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH31 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (((py + (p * sizeof(INT)))) # Int  |-> (Znth p person_y 0))
  **  (IntArray.missing_i py p 0 k person_y )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_2_pure :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (p < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Z) (x_lines)))) (PreH9 : (m = ((@Zlength Z) (y_lines)))) (PreH10 : (k = ((@Zlength (Z * Z)) (people)))) (PreH11 : (((@Zlength Z) (person_x)) = k)) (PreH12 : (((@Zlength Z) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people )) (PreH14 : (StreetCoordinateBounds x_lines )) (PreH15 : (StreetCoordinateBounds y_lines )) (PreH16 : (PeopleCoordinateBounds people )) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH18 : (0 <= p)) (PreH19 : (p <= k)) (PreH20 : (0 <= nv)) (PreH21 : (nv <= p)) (PreH22 : (0 <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Z) (vg)) = nv)) (PreH25 : (((@Zlength Z) (vk)) = nv)) (PreH26 : (((@Zlength Z) (hg)) = nh)) (PreH27 : (((@Zlength Z) (hk)) = nh)) (PreH28 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH31 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |->_)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((Znth p person_y 0) <= 1000000) ”
  &&  “ (0 <= (Znth p person_y 0)) ”
  &&  “ ((Znth (m - 1 ) y_lines 0) = 1000000) ”
  &&  “ ((Znth 0 y_lines 0) = 0) ”
  &&  “ (mono_inc y_lines ) ”
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Z) (x_lines)))) (PreH21 : (m = ((@Zlength Z) (y_lines)))) (PreH22 : (k = ((@Zlength (Z * Z)) (people)))) (PreH23 : (((@Zlength Z) (person_x)) = k)) (PreH24 : (((@Zlength Z) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people )) (PreH26 : (StreetCoordinateBounds x_lines )) (PreH27 : (StreetCoordinateBounds y_lines )) (PreH28 : (PeopleCoordinateBounds people )) (PreH29 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH30 : (0 <= p)) (PreH31 : (p <= k)) (PreH32 : (0 <= nv)) (PreH33 : (nv <= p)) (PreH34 : (0 <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Z) (vg)) = nv)) (PreH37 : (((@Zlength Z) (vk)) = nv)) (PreH38 : (((@Zlength Z) (hg)) = nh)) (PreH39 : (((@Zlength Z) (hk)) = nh)) (PreH40 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH41 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH42 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH43 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |->_)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (mono_inc y_lines ) ”
  &&  “ ((Znth 0 y_lines 0) = 0) ”
  &&  “ ((Znth (m - 1 ) y_lines 0) = 1000000) ”
  &&  “ (0 <= (Znth p person_y 0)) ”
  &&  “ ((Znth p person_y 0) <= 1000000) ”
).

Definition solver_partial_solve_wit_2_pure_split_goal_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Z) (x_lines)))) (PreH21 : (m = ((@Zlength Z) (y_lines)))) (PreH22 : (k = ((@Zlength (Z * Z)) (people)))) (PreH23 : (((@Zlength Z) (person_x)) = k)) (PreH24 : (((@Zlength Z) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people )) (PreH26 : (StreetCoordinateBounds x_lines )) (PreH27 : (StreetCoordinateBounds y_lines )) (PreH28 : (PeopleCoordinateBounds people )) (PreH29 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH30 : (0 <= p)) (PreH31 : (p <= k)) (PreH32 : (0 <= nv)) (PreH33 : (nv <= p)) (PreH34 : (0 <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Z) (vg)) = nv)) (PreH37 : (((@Zlength Z) (vk)) = nv)) (PreH38 : (((@Zlength Z) (hg)) = nh)) (PreH39 : (((@Zlength Z) (hk)) = nh)) (PreH40 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH41 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH42 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH43 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |->_)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (mono_inc y_lines ) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Z) (x_lines)))) (PreH21 : (m = ((@Zlength Z) (y_lines)))) (PreH22 : (k = ((@Zlength (Z * Z)) (people)))) (PreH23 : (((@Zlength Z) (person_x)) = k)) (PreH24 : (((@Zlength Z) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people )) (PreH26 : (StreetCoordinateBounds x_lines )) (PreH27 : (StreetCoordinateBounds y_lines )) (PreH28 : (PeopleCoordinateBounds people )) (PreH29 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH30 : (0 <= p)) (PreH31 : (p <= k)) (PreH32 : (0 <= nv)) (PreH33 : (nv <= p)) (PreH34 : (0 <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Z) (vg)) = nv)) (PreH37 : (((@Zlength Z) (vk)) = nv)) (PreH38 : (((@Zlength Z) (hg)) = nh)) (PreH39 : (((@Zlength Z) (hk)) = nh)) (PreH40 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH41 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH42 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH43 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |->_)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((Znth 0 y_lines 0) = 0) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_3 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Z) (x_lines)))) (PreH21 : (m = ((@Zlength Z) (y_lines)))) (PreH22 : (k = ((@Zlength (Z * Z)) (people)))) (PreH23 : (((@Zlength Z) (person_x)) = k)) (PreH24 : (((@Zlength Z) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people )) (PreH26 : (StreetCoordinateBounds x_lines )) (PreH27 : (StreetCoordinateBounds y_lines )) (PreH28 : (PeopleCoordinateBounds people )) (PreH29 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH30 : (0 <= p)) (PreH31 : (p <= k)) (PreH32 : (0 <= nv)) (PreH33 : (nv <= p)) (PreH34 : (0 <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Z) (vg)) = nv)) (PreH37 : (((@Zlength Z) (vk)) = nv)) (PreH38 : (((@Zlength Z) (hg)) = nh)) (PreH39 : (((@Zlength Z) (hk)) = nh)) (PreH40 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH41 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH42 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH43 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |->_)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((Znth (m - 1 ) y_lines 0) = 1000000) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_4 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Z) (x_lines)))) (PreH21 : (m = ((@Zlength Z) (y_lines)))) (PreH22 : (k = ((@Zlength (Z * Z)) (people)))) (PreH23 : (((@Zlength Z) (person_x)) = k)) (PreH24 : (((@Zlength Z) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people )) (PreH26 : (StreetCoordinateBounds x_lines )) (PreH27 : (StreetCoordinateBounds y_lines )) (PreH28 : (PeopleCoordinateBounds people )) (PreH29 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH30 : (0 <= p)) (PreH31 : (p <= k)) (PreH32 : (0 <= nv)) (PreH33 : (nv <= p)) (PreH34 : (0 <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Z) (vg)) = nv)) (PreH37 : (((@Zlength Z) (vk)) = nv)) (PreH38 : (((@Zlength Z) (hg)) = nh)) (PreH39 : (((@Zlength Z) (hk)) = nh)) (PreH40 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH41 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH42 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH43 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |->_)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= (Znth p person_y 0)) ”
.

Definition solver_partial_solve_wit_2_pure_split_goal_5 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Z) (x_lines)))) (PreH21 : (m = ((@Zlength Z) (y_lines)))) (PreH22 : (k = ((@Zlength (Z * Z)) (people)))) (PreH23 : (((@Zlength Z) (person_x)) = k)) (PreH24 : (((@Zlength Z) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people )) (PreH26 : (StreetCoordinateBounds x_lines )) (PreH27 : (StreetCoordinateBounds y_lines )) (PreH28 : (PeopleCoordinateBounds people )) (PreH29 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH30 : (0 <= p)) (PreH31 : (p <= k)) (PreH32 : (0 <= nv)) (PreH33 : (nv <= p)) (PreH34 : (0 <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Z) (vg)) = nv)) (PreH37 : (((@Zlength Z) (vk)) = nv)) (PreH38 : (((@Zlength Z) (hg)) = nh)) (PreH39 : (((@Zlength Z) (hk)) = nh)) (PreH40 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH41 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH42 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH43 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |->_)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((Znth p person_y 0) <= 1000000) ”
.

Definition solver_partial_solve_wit_2_aux :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (p < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Z) (x_lines)))) (PreH9 : (m = ((@Zlength Z) (y_lines)))) (PreH10 : (k = ((@Zlength (Z * Z)) (people)))) (PreH11 : (((@Zlength Z) (person_x)) = k)) (PreH12 : (((@Zlength Z) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people )) (PreH14 : (StreetCoordinateBounds x_lines )) (PreH15 : (StreetCoordinateBounds y_lines )) (PreH16 : (PeopleCoordinateBounds people )) (PreH17 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH18 : (0 <= p)) (PreH19 : (p <= k)) (PreH20 : (0 <= nv)) (PreH21 : (nv <= p)) (PreH22 : (0 <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Z) (vg)) = nv)) (PreH25 : (((@Zlength Z) (vk)) = nv)) (PreH26 : (((@Zlength Z) (hg)) = nh)) (PreH27 : (((@Zlength Z) (hk)) = nh)) (PreH28 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH29 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH31 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (((@Zlength Z) (y_lines)) = m) ”
  &&  “ (mono_inc y_lines ) ”
  &&  “ ((Znth 0 y_lines 0) = 0) ”
  &&  “ ((Znth (m - 1 ) y_lines 0) = 1000000) ”
  &&  “ (0 <= (Znth p person_y 0)) ”
  &&  “ ((Znth p person_y 0) <= 1000000) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_2 := solver_partial_solve_wit_2_pure -> solver_partial_solve_wit_2_aux.

Definition solver_partial_solve_wit_3 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH2 : (p < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= m)) (PreH6 : (m <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Z) (x_lines)))) (PreH10 : (m = ((@Zlength Z) (y_lines)))) (PreH11 : (k = ((@Zlength (Z * Z)) (people)))) (PreH12 : (((@Zlength Z) (person_x)) = k)) (PreH13 : (((@Zlength Z) (person_y)) = k)) (PreH14 : (Pre x_lines y_lines people )) (PreH15 : (StreetCoordinateBounds x_lines )) (PreH16 : (StreetCoordinateBounds y_lines )) (PreH17 : (PeopleCoordinateBounds people )) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH19 : (0 <= p)) (PreH20 : (p <= k)) (PreH21 : (0 <= nv)) (PreH22 : (nv <= p)) (PreH23 : (0 <= nh)) (PreH24 : (nh <= p)) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (((px + (p * sizeof(INT)))) # Int  |-> (Znth p person_x 0))
  **  (IntArray.missing_i px p 0 k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_4_pure :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH2 : (p < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= m)) (PreH6 : (m <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Z) (x_lines)))) (PreH10 : (m = ((@Zlength Z) (y_lines)))) (PreH11 : (k = ((@Zlength (Z * Z)) (people)))) (PreH12 : (((@Zlength Z) (person_x)) = k)) (PreH13 : (((@Zlength Z) (person_y)) = k)) (PreH14 : (Pre x_lines y_lines people )) (PreH15 : (StreetCoordinateBounds x_lines )) (PreH16 : (StreetCoordinateBounds y_lines )) (PreH17 : (PeopleCoordinateBounds people )) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH19 : (0 <= p)) (PreH20 : (p <= k)) (PreH21 : (0 <= nv)) (PreH22 : (nv <= p)) (PreH23 : (0 <= nh)) (PreH24 : (nh <= p)) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |->_)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((Znth p person_x 0) <= 1000000) ”
  &&  “ (0 <= (Znth p person_x 0)) ”
  &&  “ ((Znth (n - 1 ) x_lines 0) = 1000000) ”
  &&  “ ((Znth 0 x_lines 0) = 0) ”
  &&  “ (mono_inc x_lines ) ”
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Z) (x_lines)))) (PreH24 : (m = ((@Zlength Z) (y_lines)))) (PreH25 : (k = ((@Zlength (Z * Z)) (people)))) (PreH26 : (((@Zlength Z) (person_x)) = k)) (PreH27 : (((@Zlength Z) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people )) (PreH29 : (StreetCoordinateBounds x_lines )) (PreH30 : (StreetCoordinateBounds y_lines )) (PreH31 : (PeopleCoordinateBounds people )) (PreH32 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH33 : (0 <= p)) (PreH34 : (p <= k)) (PreH35 : (0 <= nv)) (PreH36 : (nv <= p)) (PreH37 : (0 <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Z) (vg)) = nv)) (PreH40 : (((@Zlength Z) (vk)) = nv)) (PreH41 : (((@Zlength Z) (hg)) = nh)) (PreH42 : (((@Zlength Z) (hk)) = nh)) (PreH43 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH44 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH45 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH46 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |->_)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (mono_inc x_lines ) ”
  &&  “ ((Znth 0 x_lines 0) = 0) ”
  &&  “ ((Znth (n - 1 ) x_lines 0) = 1000000) ”
  &&  “ (0 <= (Znth p person_x 0)) ”
  &&  “ ((Znth p person_x 0) <= 1000000) ”
).

Definition solver_partial_solve_wit_4_pure_split_goal_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Z) (x_lines)))) (PreH24 : (m = ((@Zlength Z) (y_lines)))) (PreH25 : (k = ((@Zlength (Z * Z)) (people)))) (PreH26 : (((@Zlength Z) (person_x)) = k)) (PreH27 : (((@Zlength Z) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people )) (PreH29 : (StreetCoordinateBounds x_lines )) (PreH30 : (StreetCoordinateBounds y_lines )) (PreH31 : (PeopleCoordinateBounds people )) (PreH32 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH33 : (0 <= p)) (PreH34 : (p <= k)) (PreH35 : (0 <= nv)) (PreH36 : (nv <= p)) (PreH37 : (0 <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Z) (vg)) = nv)) (PreH40 : (((@Zlength Z) (vk)) = nv)) (PreH41 : (((@Zlength Z) (hg)) = nh)) (PreH42 : (((@Zlength Z) (hk)) = nh)) (PreH43 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH44 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH45 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH46 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |->_)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (mono_inc x_lines ) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Z) (x_lines)))) (PreH24 : (m = ((@Zlength Z) (y_lines)))) (PreH25 : (k = ((@Zlength (Z * Z)) (people)))) (PreH26 : (((@Zlength Z) (person_x)) = k)) (PreH27 : (((@Zlength Z) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people )) (PreH29 : (StreetCoordinateBounds x_lines )) (PreH30 : (StreetCoordinateBounds y_lines )) (PreH31 : (PeopleCoordinateBounds people )) (PreH32 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH33 : (0 <= p)) (PreH34 : (p <= k)) (PreH35 : (0 <= nv)) (PreH36 : (nv <= p)) (PreH37 : (0 <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Z) (vg)) = nv)) (PreH40 : (((@Zlength Z) (vk)) = nv)) (PreH41 : (((@Zlength Z) (hg)) = nh)) (PreH42 : (((@Zlength Z) (hk)) = nh)) (PreH43 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH44 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH45 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH46 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |->_)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((Znth 0 x_lines 0) = 0) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_3 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Z) (x_lines)))) (PreH24 : (m = ((@Zlength Z) (y_lines)))) (PreH25 : (k = ((@Zlength (Z * Z)) (people)))) (PreH26 : (((@Zlength Z) (person_x)) = k)) (PreH27 : (((@Zlength Z) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people )) (PreH29 : (StreetCoordinateBounds x_lines )) (PreH30 : (StreetCoordinateBounds y_lines )) (PreH31 : (PeopleCoordinateBounds people )) (PreH32 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH33 : (0 <= p)) (PreH34 : (p <= k)) (PreH35 : (0 <= nv)) (PreH36 : (nv <= p)) (PreH37 : (0 <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Z) (vg)) = nv)) (PreH40 : (((@Zlength Z) (vk)) = nv)) (PreH41 : (((@Zlength Z) (hg)) = nh)) (PreH42 : (((@Zlength Z) (hk)) = nh)) (PreH43 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH44 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH45 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH46 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |->_)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((Znth (n - 1 ) x_lines 0) = 1000000) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_4 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Z) (x_lines)))) (PreH24 : (m = ((@Zlength Z) (y_lines)))) (PreH25 : (k = ((@Zlength (Z * Z)) (people)))) (PreH26 : (((@Zlength Z) (person_x)) = k)) (PreH27 : (((@Zlength Z) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people )) (PreH29 : (StreetCoordinateBounds x_lines )) (PreH30 : (StreetCoordinateBounds y_lines )) (PreH31 : (PeopleCoordinateBounds people )) (PreH32 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH33 : (0 <= p)) (PreH34 : (p <= k)) (PreH35 : (0 <= nv)) (PreH36 : (nv <= p)) (PreH37 : (0 <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Z) (vg)) = nv)) (PreH40 : (((@Zlength Z) (vk)) = nv)) (PreH41 : (((@Zlength Z) (hg)) = nh)) (PreH42 : (((@Zlength Z) (hk)) = nh)) (PreH43 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH44 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH45 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH46 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |->_)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= (Znth p person_x 0)) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_5 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Z) (x_lines)))) (PreH24 : (m = ((@Zlength Z) (y_lines)))) (PreH25 : (k = ((@Zlength (Z * Z)) (people)))) (PreH26 : (((@Zlength Z) (person_x)) = k)) (PreH27 : (((@Zlength Z) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people )) (PreH29 : (StreetCoordinateBounds x_lines )) (PreH30 : (StreetCoordinateBounds y_lines )) (PreH31 : (PeopleCoordinateBounds people )) (PreH32 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH33 : (0 <= p)) (PreH34 : (p <= k)) (PreH35 : (0 <= nv)) (PreH36 : (nv <= p)) (PreH37 : (0 <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Z) (vg)) = nv)) (PreH40 : (((@Zlength Z) (vk)) = nv)) (PreH41 : (((@Zlength Z) (hg)) = nh)) (PreH42 : (((@Zlength Z) (hk)) = nh)) (PreH43 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH44 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH45 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH46 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  ((( &( "sx" ) )) # Int  |->_)
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  ((( &( "sy" ) )) # Int  |-> retval)
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ ((Znth p person_x 0) <= 1000000) ”
.

Definition solver_partial_solve_wit_4_aux :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH2 : (p < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= m)) (PreH6 : (m <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Z) (x_lines)))) (PreH10 : (m = ((@Zlength Z) (y_lines)))) (PreH11 : (k = ((@Zlength (Z * Z)) (people)))) (PreH12 : (((@Zlength Z) (person_x)) = k)) (PreH13 : (((@Zlength Z) (person_y)) = k)) (PreH14 : (Pre x_lines y_lines people )) (PreH15 : (StreetCoordinateBounds x_lines )) (PreH16 : (StreetCoordinateBounds y_lines )) (PreH17 : (PeopleCoordinateBounds people )) (PreH18 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH19 : (0 <= p)) (PreH20 : (p <= k)) (PreH21 : (0 <= nv)) (PreH22 : (nv <= p)) (PreH23 : (0 <= nh)) (PreH24 : (nh <= p)) (PreH25 : (((@Zlength Z) (vg)) = nv)) (PreH26 : (((@Zlength Z) (vk)) = nv)) (PreH27 : (((@Zlength Z) (hg)) = nh)) (PreH28 : (((@Zlength Z) (hk)) = nh)) (PreH29 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH30 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH31 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH32 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (x_lines)) = n) ”
  &&  “ (mono_inc x_lines ) ”
  &&  “ ((Znth 0 x_lines 0) = 0) ”
  &&  “ ((Znth (n - 1 ) x_lines 0) = 1000000) ”
  &&  “ (0 <= (Znth p person_x 0)) ”
  &&  “ ((Znth p person_x 0) <= 1000000) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_4 := solver_partial_solve_wit_4_pure -> solver_partial_solve_wit_4_aux.

Definition solver_partial_solve_wit_5 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval >= 0)) (PreH2 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH3 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (0 <= p)) (PreH22 : (p <= k)) (PreH23 : (0 <= nv)) (PreH24 : (nv <= p)) (PreH25 : (0 <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (retval >= 0) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (((va_grp + (nv * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i va_grp nv nv k vg_tail )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_6 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval >= 0)) (PreH2 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH3 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (0 <= p)) (PreH22 : (p <= k)) (PreH23 : (0 <= nv)) (PreH24 : (nv <= p)) (PreH25 : (0 <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg va_grp nv k ((@replace_Znth Z) ((nv - nv )) (retval) (vg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (retval >= 0) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (((px + (p * sizeof(INT)))) # Int  |-> (Znth p person_x 0))
  **  (IntArray.missing_i px p 0 k person_x )
  **  (IntArray.seg va_grp nv k ((@replace_Znth Z) ((nv - nv )) (retval) (vg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_7 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval >= 0)) (PreH2 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH3 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (0 <= p)) (PreH22 : (p <= k)) (PreH23 : (0 <= nv)) (PreH24 : (nv <= p)) (PreH25 : (0 <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full px k person_x )
  **  (IntArray.seg va_grp nv k ((@replace_Znth Z) ((nv - nv )) (retval) (vg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (retval >= 0) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (((va_key + (nv * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i va_key nv nv k vk_tail )
  **  (IntArray.full px k person_x )
  **  (IntArray.seg va_grp nv k ((@replace_Znth Z) ((nv - nv )) (retval) (vg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_8 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 >= 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (retval_2 >= 0) ”
  &&  “ (retval < 0) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (((ha_grp + (nh * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ha_grp nh nh k hg_tail )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_9 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 >= 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.seg ha_grp nh k ((@replace_Znth Z) ((nh - nh )) (retval_2) (hg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (retval_2 >= 0) ”
  &&  “ (retval < 0) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (((py + (p * sizeof(INT)))) # Int  |-> (Znth p person_y 0))
  **  (IntArray.missing_i py p 0 k person_y )
  **  (IntArray.seg ha_grp nh k ((@replace_Znth Z) ((nh - nh )) (retval_2) (hg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_10 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (p: Z) (nv: Z) (nh: Z) (retval: Z) (retval_2: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval_2 >= 0)) (PreH2 : (retval < 0)) (PreH3 : (StripIndex x_lines (Znth p person_x 0) retval_2 )) (PreH4 : (StripIndex y_lines (Znth p person_y 0) retval )) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Z) (x_lines)))) (PreH13 : (m = ((@Zlength Z) (y_lines)))) (PreH14 : (k = ((@Zlength (Z * Z)) (people)))) (PreH15 : (((@Zlength Z) (person_x)) = k)) (PreH16 : (((@Zlength Z) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people )) (PreH18 : (StreetCoordinateBounds x_lines )) (PreH19 : (StreetCoordinateBounds y_lines )) (PreH20 : (PeopleCoordinateBounds people )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH22 : (0 <= p)) (PreH23 : (p <= k)) (PreH24 : (0 <= nv)) (PreH25 : (nv <= p)) (PreH26 : (0 <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Z) (vg)) = nv)) (PreH29 : (((@Zlength Z) (vk)) = nv)) (PreH30 : (((@Zlength Z) (hg)) = nh)) (PreH31 : (((@Zlength Z) (hk)) = nh)) (PreH32 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH34 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH35 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk )) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk )),
  (IntArray.full py k person_y )
  **  (IntArray.seg ha_grp nh k ((@replace_Znth Z) ((nh - nh )) (retval_2) (hg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (retval_2 >= 0) ”
  &&  “ (retval < 0) ”
  &&  “ (StripIndex x_lines (Znth p person_x 0) retval_2 ) ”
  &&  “ (StripIndex y_lines (Znth p person_y 0) retval ) ”
  &&  “ (p < k) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (0 <= p) ”
  &&  “ (p <= k) ”
  &&  “ (0 <= nv) ”
  &&  “ (nv <= p) ”
  &&  “ (0 <= nh) ”
  &&  “ (nh <= p) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk ) ”
  &&  (((ha_key + (nh * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ha_key nh nh k hk_tail )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg ha_grp nh k ((@replace_Znth Z) ((nh - nh )) (retval_2) (hg_tail)) )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
.

Definition solver_partial_solve_wit_11_pure :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (((@Zlength Z) (vg)) = nv)) (PreH18 : (((@Zlength Z) (vk)) = nv)) (PreH19 : (((@Zlength Z) (hg)) = nh)) (PreH20 : (((@Zlength Z) (hk)) = nh)) (PreH21 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH22 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH23 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH24 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH25 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH26 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (nv <= k) ”
  &&  “ (0 <= nv) ”
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= m)) (PreH14 : (m <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= 300000)) (PreH17 : (n = ((@Zlength Z) (x_lines)))) (PreH18 : (m = ((@Zlength Z) (y_lines)))) (PreH19 : (k = ((@Zlength (Z * Z)) (people)))) (PreH20 : (((@Zlength Z) (person_x)) = k)) (PreH21 : (((@Zlength Z) (person_y)) = k)) (PreH22 : (Pre x_lines y_lines people )) (PreH23 : (StreetCoordinateBounds x_lines )) (PreH24 : (StreetCoordinateBounds y_lines )) (PreH25 : (PeopleCoordinateBounds people )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= nv) ”
  &&  “ (nv <= k) ”
).

Definition solver_partial_solve_wit_11_pure_split_goal_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= m)) (PreH14 : (m <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= 300000)) (PreH17 : (n = ((@Zlength Z) (x_lines)))) (PreH18 : (m = ((@Zlength Z) (y_lines)))) (PreH19 : (k = ((@Zlength (Z * Z)) (people)))) (PreH20 : (((@Zlength Z) (person_x)) = k)) (PreH21 : (((@Zlength Z) (person_y)) = k)) (PreH22 : (Pre x_lines y_lines people )) (PreH23 : (StreetCoordinateBounds x_lines )) (PreH24 : (StreetCoordinateBounds y_lines )) (PreH25 : (PeopleCoordinateBounds people )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= nv) ”
.

Definition solver_partial_solve_wit_11_pure_split_goal_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= m)) (PreH14 : (m <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= 300000)) (PreH17 : (n = ((@Zlength Z) (x_lines)))) (PreH18 : (m = ((@Zlength Z) (y_lines)))) (PreH19 : (k = ((@Zlength (Z * Z)) (people)))) (PreH20 : (((@Zlength Z) (person_x)) = k)) (PreH21 : (((@Zlength Z) (person_y)) = k)) (PreH22 : (Pre x_lines y_lines people )) (PreH23 : (StreetCoordinateBounds x_lines )) (PreH24 : (StreetCoordinateBounds y_lines )) (PreH25 : (PeopleCoordinateBounds people )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH27 : (((@Zlength Z) (vg)) = nv)) (PreH28 : (((@Zlength Z) (vk)) = nv)) (PreH29 : (((@Zlength Z) (hg)) = nh)) (PreH30 : (((@Zlength Z) (hk)) = nh)) (PreH31 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH32 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH33 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH34 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH35 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (nv <= k) ”
.

Definition solver_partial_solve_wit_11_aux :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z)  `(Inhabited (Z * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Z) (x_lines)))) (PreH8 : (m = ((@Zlength Z) (y_lines)))) (PreH9 : (k = ((@Zlength (Z * Z)) (people)))) (PreH10 : (((@Zlength Z) (person_x)) = k)) (PreH11 : (((@Zlength Z) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people )) (PreH13 : (StreetCoordinateBounds x_lines )) (PreH14 : (StreetCoordinateBounds y_lines )) (PreH15 : (PeopleCoordinateBounds people )) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH17 : (((@Zlength Z) (vg)) = nv)) (PreH18 : (((@Zlength Z) (vk)) = nv)) (PreH19 : (((@Zlength Z) (hg)) = nh)) (PreH20 : (((@Zlength Z) (hk)) = nh)) (PreH21 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH22 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH23 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH24 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH25 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH26 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.full va_grp nv vg )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= nv) ”
  &&  “ (nv <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people k vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk ) ”
  &&  (IntArray.full va_grp nv vg )
  **  (IntArray.full va_key nv vk )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_11 := solver_partial_solve_wit_11_pure -> solver_partial_solve_wit_11_aux.

Definition solver_partial_solve_wit_12_pure :=
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after)) = nv)) (PreH2 : (((@Zlength Z) (keys_after)) = nv)) (PreH3 : (ParallelPermutation vg vk groups_after keys_after )) (PreH4 : (PairCountPrefix vg vk nv retval )) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (((@Zlength Z) (vg)) = nv)) (PreH22 : (((@Zlength Z) (vk)) = nv)) (PreH23 : (((@Zlength Z) (hg)) = nh)) (PreH24 : (((@Zlength Z) (hk)) = nh)) (PreH25 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH26 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH27 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH28 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH29 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH30 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (nh <= k) ”
  &&  “ (0 <= nh) ”
) \/
(
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((@Zlength Z) (groups_after)) = nv)) (PreH12 : (((@Zlength Z) (keys_after)) = nv)) (PreH13 : (ParallelPermutation vg vk groups_after keys_after )) (PreH14 : (PairCountPrefix vg vk nv retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= m)) (PreH18 : (m <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= 300000)) (PreH21 : (n = ((@Zlength Z) (x_lines)))) (PreH22 : (m = ((@Zlength Z) (y_lines)))) (PreH23 : (k = ((@Zlength (Z * Z)) (people)))) (PreH24 : (((@Zlength Z) (person_x)) = k)) (PreH25 : (((@Zlength Z) (person_y)) = k)) (PreH26 : (Pre x_lines y_lines people )) (PreH27 : (StreetCoordinateBounds x_lines )) (PreH28 : (StreetCoordinateBounds y_lines )) (PreH29 : (PeopleCoordinateBounds people )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH31 : (((@Zlength Z) (vg)) = nv)) (PreH32 : (((@Zlength Z) (vk)) = nv)) (PreH33 : (((@Zlength Z) (hg)) = nh)) (PreH34 : (((@Zlength Z) (hk)) = nh)) (PreH35 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH36 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH37 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH38 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH39 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH40 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= nh) ”
  &&  “ (nh <= k) ”
).

Definition solver_partial_solve_wit_12_pure_split_goal_1 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((@Zlength Z) (groups_after)) = nv)) (PreH12 : (((@Zlength Z) (keys_after)) = nv)) (PreH13 : (ParallelPermutation vg vk groups_after keys_after )) (PreH14 : (PairCountPrefix vg vk nv retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= m)) (PreH18 : (m <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= 300000)) (PreH21 : (n = ((@Zlength Z) (x_lines)))) (PreH22 : (m = ((@Zlength Z) (y_lines)))) (PreH23 : (k = ((@Zlength (Z * Z)) (people)))) (PreH24 : (((@Zlength Z) (person_x)) = k)) (PreH25 : (((@Zlength Z) (person_y)) = k)) (PreH26 : (Pre x_lines y_lines people )) (PreH27 : (StreetCoordinateBounds x_lines )) (PreH28 : (StreetCoordinateBounds y_lines )) (PreH29 : (PeopleCoordinateBounds people )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH31 : (((@Zlength Z) (vg)) = nv)) (PreH32 : (((@Zlength Z) (vk)) = nv)) (PreH33 : (((@Zlength Z) (hg)) = nh)) (PreH34 : (((@Zlength Z) (hk)) = nh)) (PreH35 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH36 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH37 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH38 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH39 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH40 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= nh) ”
.

Definition solver_partial_solve_wit_12_pure_split_goal_2 :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((@Zlength Z) (groups_after)) = nv)) (PreH12 : (((@Zlength Z) (keys_after)) = nv)) (PreH13 : (ParallelPermutation vg vk groups_after keys_after )) (PreH14 : (PairCountPrefix vg vk nv retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= m)) (PreH18 : (m <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= 300000)) (PreH21 : (n = ((@Zlength Z) (x_lines)))) (PreH22 : (m = ((@Zlength Z) (y_lines)))) (PreH23 : (k = ((@Zlength (Z * Z)) (people)))) (PreH24 : (((@Zlength Z) (person_x)) = k)) (PreH25 : (((@Zlength Z) (person_y)) = k)) (PreH26 : (Pre x_lines y_lines people )) (PreH27 : (StreetCoordinateBounds x_lines )) (PreH28 : (StreetCoordinateBounds y_lines )) (PreH29 : (PeopleCoordinateBounds people )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH31 : (((@Zlength Z) (vg)) = nv)) (PreH32 : (((@Zlength Z) (vk)) = nv)) (PreH33 : (((@Zlength Z) (hg)) = nh)) (PreH34 : (((@Zlength Z) (hk)) = nh)) (PreH35 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH36 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH37 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH38 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH39 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH40 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  ((( &( "xs" ) )) # Ptr  |-> xs)
  **  ((( &( "ys" ) )) # Ptr  |-> ys)
  **  ((( &( "px" ) )) # Ptr  |-> px)
  **  ((( &( "py" ) )) # Ptr  |-> py)
  **  ((( &( "va_grp" ) )) # Ptr  |-> va_grp)
  **  ((( &( "va_key" ) )) # Ptr  |-> va_key)
  **  ((( &( "ha_grp" ) )) # Ptr  |-> ha_grp)
  **  ((( &( "ha_key" ) )) # Ptr  |-> ha_key)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "nv" ) )) # Int  |-> nv)
  **  ((( &( "nh" ) )) # Int  |-> nh)
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (nh <= k) ”
.

Definition solver_partial_solve_wit_12_aux :=
forall (x_lines: (@list Z)) (y_lines: (@list Z)) (people: (@list (Z * Z))) (person_x: (@list Z)) (person_y: (@list Z)) (xs: Z) (n: Z) (ys: Z) (m: Z) (px: Z) (py: Z) (k: Z) (va_grp: Z) (va_key: Z) (ha_grp: Z) (ha_key: Z) (vg: (@list Z)) (vk: (@list Z)) (hg: (@list Z)) (hk: (@list Z)) (vg_tail: (@list Z)) (vk_tail: (@list Z)) (hg_tail: (@list Z)) (hk_tail: (@list Z)) (nv: Z) (nh: Z) (retval: Z) (groups_after: (@list Z)) (keys_after: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (((@Zlength Z) (groups_after)) = nv)) (PreH2 : (((@Zlength Z) (keys_after)) = nv)) (PreH3 : (ParallelPermutation vg vk groups_after keys_after )) (PreH4 : (PairCountPrefix vg vk nv retval )) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Z) (x_lines)))) (PreH12 : (m = ((@Zlength Z) (y_lines)))) (PreH13 : (k = ((@Zlength (Z * Z)) (people)))) (PreH14 : (((@Zlength Z) (person_x)) = k)) (PreH15 : (((@Zlength Z) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people )) (PreH17 : (StreetCoordinateBounds x_lines )) (PreH18 : (StreetCoordinateBounds y_lines )) (PreH19 : (PeopleCoordinateBounds people )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant))))))) (PreH21 : (((@Zlength Z) (vg)) = nv)) (PreH22 : (((@Zlength Z) (vk)) = nv)) (PreH23 : (((@Zlength Z) (hg)) = nh)) (PreH24 : (((@Zlength Z) (hk)) = nh)) (PreH25 : (((@Zlength Z) (vg_tail)) = (k - nv ))) (PreH26 : (((@Zlength Z) (vk_tail)) = (k - nv ))) (PreH27 : (((@Zlength Z) (hg_tail)) = (k - nh ))) (PreH28 : (((@Zlength Z) (hk_tail)) = (k - nh ))) (PreH29 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk )) (PreH30 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk )),
  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.full ha_grp nh hg )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.seg ha_key nh k hk_tail )
|--
  “ (0 <= nh) ”
  &&  “ (nh <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (groups_after)) = nv) ”
  &&  “ (((@Zlength Z) (keys_after)) = nv) ”
  &&  “ (ParallelPermutation vg vk groups_after keys_after ) ”
  &&  “ (PairCountPrefix vg vk nv retval ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 200000) ”
  &&  “ (2 <= k) ”
  &&  “ (k <= 300000) ”
  &&  “ (n = ((@Zlength Z) (x_lines))) ”
  &&  “ (m = ((@Zlength Z) (y_lines))) ”
  &&  “ (k = ((@Zlength (Z * Z)) (people))) ”
  &&  “ (((@Zlength Z) (person_x)) = k) ”
  &&  “ (((@Zlength Z) (person_y)) = k) ”
  &&  “ (Pre x_lines y_lines people ) ”
  &&  “ (StreetCoordinateBounds x_lines ) ”
  &&  “ (StreetCoordinateBounds y_lines ) ”
  &&  “ (PeopleCoordinateBounds people ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < k)) -> (((Znth q person_x 0) = ((@fst Z Z) ((Znth q people inhabitant)))) /\ ((Znth q person_y 0) = ((@snd Z Z) ((Znth q people inhabitant)))))) ”
  &&  “ (((@Zlength Z) (vg)) = nv) ”
  &&  “ (((@Zlength Z) (vk)) = nv) ”
  &&  “ (((@Zlength Z) (hg)) = nh) ”
  &&  “ (((@Zlength Z) (hk)) = nh) ”
  &&  “ (((@Zlength Z) (vg_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (vk_tail)) = (k - nv )) ”
  &&  “ (((@Zlength Z) (hg_tail)) = (k - nh )) ”
  &&  “ (((@Zlength Z) (hk_tail)) = (k - nh )) ”
  &&  “ (ClassifiedPrefix x_lines y_lines people k vg vk hg hk ) ”
  &&  “ (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk ) ”
  &&  (IntArray.full ha_grp nh hg )
  **  (IntArray.full ha_key nh hk )
  **  (IntArray.full va_grp nv groups_after )
  **  (IntArray.full va_key nv keys_after )
  **  (IntArray.full xs n x_lines )
  **  (IntArray.full ys m y_lines )
  **  (IntArray.full px k person_x )
  **  (IntArray.full py k person_y )
  **  (IntArray.seg va_grp nv k vg_tail )
  **  (IntArray.seg va_key nv k vk_tail )
  **  (IntArray.seg ha_grp nh k hg_tail )
  **  (IntArray.seg ha_key nh k hk_tail )
.

Definition solver_partial_solve_wit_12 := solver_partial_solve_wit_12_pure -> solver_partial_solve_wit_12_aux.

Module Type VC_Correct.


Axiom proof_of_strip_safety_wit_1 : strip_safety_wit_1.
Axiom proof_of_strip_safety_wit_2 : strip_safety_wit_2.
Axiom proof_of_strip_safety_wit_3 : strip_safety_wit_3.
Axiom proof_of_strip_safety_wit_4 : strip_safety_wit_4.
Axiom proof_of_strip_safety_wit_5 : strip_safety_wit_5.
Axiom proof_of_strip_safety_wit_6 : strip_safety_wit_6.
Axiom proof_of_strip_safety_wit_7 : strip_safety_wit_7.
Axiom proof_of_strip_safety_wit_8 : strip_safety_wit_8.
Axiom proof_of_strip_safety_wit_9 : strip_safety_wit_9.
Axiom proof_of_strip_safety_wit_10 : strip_safety_wit_10.
Axiom proof_of_strip_safety_wit_11 : strip_safety_wit_11.
Axiom proof_of_strip_safety_wit_12 : strip_safety_wit_12.
Axiom proof_of_strip_safety_wit_13 : strip_safety_wit_13.
Axiom proof_of_strip_safety_wit_14 : strip_safety_wit_14.
Axiom proof_of_strip_safety_wit_15 : strip_safety_wit_15.
Axiom proof_of_strip_safety_wit_16 : strip_safety_wit_16.
Axiom proof_of_strip_safety_wit_17 : strip_safety_wit_17.
Axiom proof_of_strip_safety_wit_18 : strip_safety_wit_18.
Axiom proof_of_strip_safety_wit_19 : strip_safety_wit_19.
Axiom proof_of_strip_safety_wit_20 : strip_safety_wit_20.
Axiom proof_of_strip_safety_wit_21 : strip_safety_wit_21.
Axiom proof_of_strip_safety_wit_22 : strip_safety_wit_22.
Axiom proof_of_strip_safety_wit_23 : strip_safety_wit_23.
Axiom proof_of_strip_safety_wit_24 : strip_safety_wit_24.
Axiom proof_of_strip_safety_wit_25 : strip_safety_wit_25.
Axiom proof_of_strip_safety_wit_26 : strip_safety_wit_26.
Axiom proof_of_strip_safety_wit_27 : strip_safety_wit_27.
Axiom proof_of_strip_safety_wit_28 : strip_safety_wit_28.
Axiom proof_of_strip_safety_wit_29 : strip_safety_wit_29.
Axiom proof_of_strip_safety_wit_30 : strip_safety_wit_30.
Axiom proof_of_strip_safety_wit_31 : strip_safety_wit_31.
Axiom proof_of_strip_safety_wit_32 : strip_safety_wit_32.
Axiom proof_of_strip_safety_wit_33 : strip_safety_wit_33.
Axiom proof_of_strip_entail_wit_1 : strip_entail_wit_1.
Axiom proof_of_strip_entail_wit_2_1 : strip_entail_wit_2_1.
Axiom proof_of_strip_entail_wit_2_2 : strip_entail_wit_2_2.
Axiom proof_of_strip_entail_wit_2_3 : strip_entail_wit_2_3.
Axiom proof_of_strip_entail_wit_3_1 : strip_entail_wit_3_1.
Axiom proof_of_strip_entail_wit_3_2 : strip_entail_wit_3_2.
Axiom proof_of_strip_entail_wit_3_3 : strip_entail_wit_3_3.
Axiom proof_of_strip_entail_wit_3_4 : strip_entail_wit_3_4.
Axiom proof_of_strip_entail_wit_3_5 : strip_entail_wit_3_5.
Axiom proof_of_strip_entail_wit_3_6 : strip_entail_wit_3_6.
Axiom proof_of_strip_return_wit_1 : strip_return_wit_1.
Axiom proof_of_strip_return_wit_2 : strip_return_wit_2.
Axiom proof_of_strip_return_wit_3 : strip_return_wit_3.
Axiom proof_of_strip_return_wit_4 : strip_return_wit_4.
Axiom proof_of_strip_return_wit_5 : strip_return_wit_5.
Axiom proof_of_strip_return_wit_6 : strip_return_wit_6.
Axiom proof_of_strip_partial_solve_wit_1 : strip_partial_solve_wit_1.
Axiom proof_of_strip_partial_solve_wit_2 : strip_partial_solve_wit_2.
Axiom proof_of_strip_partial_solve_wit_3 : strip_partial_solve_wit_3.
Axiom proof_of_strip_partial_solve_wit_4 : strip_partial_solve_wit_4.
Axiom proof_of_strip_partial_solve_wit_5 : strip_partial_solve_wit_5.
Axiom proof_of_strip_partial_solve_wit_6 : strip_partial_solve_wit_6.
Axiom proof_of_item_less_return_wit_1 : item_less_return_wit_1.
Axiom proof_of_item_less_return_wit_2 : item_less_return_wit_2.
Axiom proof_of_item_less_return_wit_3 : item_less_return_wit_3.
Axiom proof_of_item_less_return_wit_4 : item_less_return_wit_4.
Axiom proof_of_sift_items_safety_wit_1 : sift_items_safety_wit_1.
Axiom proof_of_sift_items_safety_wit_2 : sift_items_safety_wit_2.
Axiom proof_of_sift_items_safety_wit_3 : sift_items_safety_wit_3.
Axiom proof_of_sift_items_safety_wit_4 : sift_items_safety_wit_4.
Axiom proof_of_sift_items_safety_wit_5 : sift_items_safety_wit_5.
Axiom proof_of_sift_items_safety_wit_6 : sift_items_safety_wit_6.
Axiom proof_of_sift_items_safety_wit_7 : sift_items_safety_wit_7.
Axiom proof_of_sift_items_safety_wit_8 : sift_items_safety_wit_8.
Axiom proof_of_sift_items_safety_wit_9 : sift_items_safety_wit_9.
Axiom proof_of_sift_items_safety_wit_10 : sift_items_safety_wit_10.
Axiom proof_of_sift_items_safety_wit_11 : sift_items_safety_wit_11.
Axiom proof_of_sift_items_safety_wit_12 : sift_items_safety_wit_12.
Axiom proof_of_sift_items_safety_wit_13 : sift_items_safety_wit_13.
Axiom proof_of_sift_items_safety_wit_14 : sift_items_safety_wit_14.
Axiom proof_of_sift_items_safety_wit_15 : sift_items_safety_wit_15.
Axiom proof_of_sift_items_safety_wit_16 : sift_items_safety_wit_16.
Axiom proof_of_sift_items_safety_wit_17 : sift_items_safety_wit_17.
Axiom proof_of_sift_items_safety_wit_18 : sift_items_safety_wit_18.
Axiom proof_of_sift_items_safety_wit_19 : sift_items_safety_wit_19.
Axiom proof_of_sift_items_safety_wit_20 : sift_items_safety_wit_20.
Axiom proof_of_sift_items_safety_wit_21 : sift_items_safety_wit_21.
Axiom proof_of_sift_items_safety_wit_22 : sift_items_safety_wit_22.
Axiom proof_of_sift_items_safety_wit_23 : sift_items_safety_wit_23.
Axiom proof_of_sift_items_safety_wit_24 : sift_items_safety_wit_24.
Axiom proof_of_sift_items_entail_wit_1 : sift_items_entail_wit_1.
Axiom proof_of_sift_items_entail_wit_2_1 : sift_items_entail_wit_2_1.
Axiom proof_of_sift_items_entail_wit_2_2 : sift_items_entail_wit_2_2.
Axiom proof_of_sift_items_entail_wit_2_3 : sift_items_entail_wit_2_3.
Axiom proof_of_sift_items_entail_wit_2_4 : sift_items_entail_wit_2_4.
Axiom proof_of_sift_items_entail_wit_3_1 : sift_items_entail_wit_3_1.
Axiom proof_of_sift_items_entail_wit_3_2 : sift_items_entail_wit_3_2.
Axiom proof_of_sift_items_entail_wit_3_3 : sift_items_entail_wit_3_3.
Axiom proof_of_sift_items_entail_wit_4_1 : sift_items_entail_wit_4_1.
Axiom proof_of_sift_items_entail_wit_4_2 : sift_items_entail_wit_4_2.
Axiom proof_of_sift_items_entail_wit_4_3 : sift_items_entail_wit_4_3.
Axiom proof_of_sift_items_entail_wit_4_4 : sift_items_entail_wit_4_4.
Axiom proof_of_sift_items_entail_wit_5_1 : sift_items_entail_wit_5_1.
Axiom proof_of_sift_items_entail_wit_5_2 : sift_items_entail_wit_5_2.
Axiom proof_of_sift_items_entail_wit_6 : sift_items_entail_wit_6.
Axiom proof_of_sift_items_return_wit_1 : sift_items_return_wit_1.
Axiom proof_of_sift_items_return_wit_2 : sift_items_return_wit_2.
Axiom proof_of_sift_items_partial_solve_wit_1 : sift_items_partial_solve_wit_1.
Axiom proof_of_sift_items_partial_solve_wit_2 : sift_items_partial_solve_wit_2.
Axiom proof_of_sift_items_partial_solve_wit_3 : sift_items_partial_solve_wit_3.
Axiom proof_of_sift_items_partial_solve_wit_4 : sift_items_partial_solve_wit_4.
Axiom proof_of_sift_items_partial_solve_wit_5 : sift_items_partial_solve_wit_5.
Axiom proof_of_sift_items_partial_solve_wit_6 : sift_items_partial_solve_wit_6.
Axiom proof_of_sift_items_partial_solve_wit_7 : sift_items_partial_solve_wit_7.
Axiom proof_of_sift_items_partial_solve_wit_8 : sift_items_partial_solve_wit_8.
Axiom proof_of_sift_items_partial_solve_wit_9 : sift_items_partial_solve_wit_9.
Axiom proof_of_sift_items_partial_solve_wit_10 : sift_items_partial_solve_wit_10.
Axiom proof_of_sift_items_partial_solve_wit_11 : sift_items_partial_solve_wit_11.
Axiom proof_of_sift_items_partial_solve_wit_12 : sift_items_partial_solve_wit_12.
Axiom proof_of_sift_items_partial_solve_wit_13 : sift_items_partial_solve_wit_13.
Axiom proof_of_sift_items_partial_solve_wit_14 : sift_items_partial_solve_wit_14.
Axiom proof_of_sift_items_partial_solve_wit_15 : sift_items_partial_solve_wit_15.
Axiom proof_of_sift_items_partial_solve_wit_16 : sift_items_partial_solve_wit_16.
Axiom proof_of_sift_items_partial_solve_wit_17 : sift_items_partial_solve_wit_17.
Axiom proof_of_sift_items_partial_solve_wit_18 : sift_items_partial_solve_wit_18.
Axiom proof_of_sift_items_partial_solve_wit_19 : sift_items_partial_solve_wit_19.
Axiom proof_of_sift_items_partial_solve_wit_20 : sift_items_partial_solve_wit_20.
Axiom proof_of_sift_items_partial_solve_wit_21 : sift_items_partial_solve_wit_21.
Axiom proof_of_sift_items_partial_solve_wit_22 : sift_items_partial_solve_wit_22.
Axiom proof_of_sift_items_partial_solve_wit_23 : sift_items_partial_solve_wit_23.
Axiom proof_of_sift_items_partial_solve_wit_24 : sift_items_partial_solve_wit_24.
Axiom proof_of_sift_items_partial_solve_wit_25 : sift_items_partial_solve_wit_25.
Axiom proof_of_sift_items_partial_solve_wit_26 : sift_items_partial_solve_wit_26.
Axiom proof_of_sort_items_safety_wit_1 : sort_items_safety_wit_1.
Axiom proof_of_sort_items_safety_wit_2 : sort_items_safety_wit_2.
Axiom proof_of_sort_items_safety_wit_3 : sort_items_safety_wit_3.
Axiom proof_of_sort_items_safety_wit_4 : sort_items_safety_wit_4.
Axiom proof_of_sort_items_safety_wit_5 : sort_items_safety_wit_5.
Axiom proof_of_sort_items_safety_wit_6 : sort_items_safety_wit_6.
Axiom proof_of_sort_items_safety_wit_7 : sort_items_safety_wit_7.
Axiom proof_of_sort_items_safety_wit_8 : sort_items_safety_wit_8.
Axiom proof_of_sort_items_safety_wit_9 : sort_items_safety_wit_9.
Axiom proof_of_sort_items_safety_wit_10 : sort_items_safety_wit_10.
Axiom proof_of_sort_items_safety_wit_11 : sort_items_safety_wit_11.
Axiom proof_of_sort_items_safety_wit_12 : sort_items_safety_wit_12.
Axiom proof_of_sort_items_safety_wit_13 : sort_items_safety_wit_13.
Axiom proof_of_sort_items_safety_wit_14 : sort_items_safety_wit_14.
Axiom proof_of_sort_items_safety_wit_15 : sort_items_safety_wit_15.
Axiom proof_of_sort_items_safety_wit_16 : sort_items_safety_wit_16.
Axiom proof_of_sort_items_safety_wit_17 : sort_items_safety_wit_17.
Axiom proof_of_sort_items_safety_wit_18 : sort_items_safety_wit_18.
Axiom proof_of_sort_items_safety_wit_19 : sort_items_safety_wit_19.
Axiom proof_of_sort_items_safety_wit_20 : sort_items_safety_wit_20.
Axiom proof_of_sort_items_safety_wit_21 : sort_items_safety_wit_21.
Axiom proof_of_sort_items_entail_wit_1 : sort_items_entail_wit_1.
Axiom proof_of_sort_items_entail_wit_2 : sort_items_entail_wit_2.
Axiom proof_of_sort_items_entail_wit_3 : sort_items_entail_wit_3.
Axiom proof_of_sort_items_entail_wit_4 : sort_items_entail_wit_4.
Axiom proof_of_sort_items_entail_wit_5 : sort_items_entail_wit_5.
Axiom proof_of_sort_items_return_wit_1 : sort_items_return_wit_1.
Axiom proof_of_sort_items_partial_solve_wit_1_pure : sort_items_partial_solve_wit_1_pure.
Axiom proof_of_sort_items_partial_solve_wit_1 : sort_items_partial_solve_wit_1.
Axiom proof_of_sort_items_partial_solve_wit_2 : sort_items_partial_solve_wit_2.
Axiom proof_of_sort_items_partial_solve_wit_3 : sort_items_partial_solve_wit_3.
Axiom proof_of_sort_items_partial_solve_wit_4 : sort_items_partial_solve_wit_4.
Axiom proof_of_sort_items_partial_solve_wit_5 : sort_items_partial_solve_wit_5.
Axiom proof_of_sort_items_partial_solve_wit_6 : sort_items_partial_solve_wit_6.
Axiom proof_of_sort_items_partial_solve_wit_7 : sort_items_partial_solve_wit_7.
Axiom proof_of_sort_items_partial_solve_wit_8 : sort_items_partial_solve_wit_8.
Axiom proof_of_sort_items_partial_solve_wit_9 : sort_items_partial_solve_wit_9.
Axiom proof_of_sort_items_partial_solve_wit_10_pure : sort_items_partial_solve_wit_10_pure.
Axiom proof_of_sort_items_partial_solve_wit_10 : sort_items_partial_solve_wit_10.
Axiom proof_of_count_pairs_safety_wit_1 : count_pairs_safety_wit_1.
Axiom proof_of_count_pairs_safety_wit_2 : count_pairs_safety_wit_2.
Axiom proof_of_count_pairs_safety_wit_3 : count_pairs_safety_wit_3.
Axiom proof_of_count_pairs_safety_wit_4 : count_pairs_safety_wit_4.
Axiom proof_of_count_pairs_safety_wit_5 : count_pairs_safety_wit_5.
Axiom proof_of_count_pairs_safety_wit_6 : count_pairs_safety_wit_6.
Axiom proof_of_count_pairs_safety_wit_7 : count_pairs_safety_wit_7.
Axiom proof_of_count_pairs_safety_wit_8 : count_pairs_safety_wit_8.
Axiom proof_of_count_pairs_safety_wit_9 : count_pairs_safety_wit_9.
Axiom proof_of_count_pairs_safety_wit_10 : count_pairs_safety_wit_10.
Axiom proof_of_count_pairs_safety_wit_11 : count_pairs_safety_wit_11.
Axiom proof_of_count_pairs_safety_wit_12 : count_pairs_safety_wit_12.
Axiom proof_of_count_pairs_safety_wit_13 : count_pairs_safety_wit_13.
Axiom proof_of_count_pairs_safety_wit_14 : count_pairs_safety_wit_14.
Axiom proof_of_count_pairs_safety_wit_15 : count_pairs_safety_wit_15.
Axiom proof_of_count_pairs_safety_wit_16 : count_pairs_safety_wit_16.
Axiom proof_of_count_pairs_safety_wit_17 : count_pairs_safety_wit_17.
Axiom proof_of_count_pairs_safety_wit_18 : count_pairs_safety_wit_18.
Axiom proof_of_count_pairs_safety_wit_19 : count_pairs_safety_wit_19.
Axiom proof_of_count_pairs_safety_wit_20 : count_pairs_safety_wit_20.
Axiom proof_of_count_pairs_safety_wit_21 : count_pairs_safety_wit_21.
Axiom proof_of_count_pairs_safety_wit_22 : count_pairs_safety_wit_22.
Axiom proof_of_count_pairs_safety_wit_23 : count_pairs_safety_wit_23.
Axiom proof_of_count_pairs_safety_wit_24 : count_pairs_safety_wit_24.
Axiom proof_of_count_pairs_safety_wit_25 : count_pairs_safety_wit_25.
Axiom proof_of_count_pairs_safety_wit_26 : count_pairs_safety_wit_26.
Axiom proof_of_count_pairs_safety_wit_27 : count_pairs_safety_wit_27.
Axiom proof_of_count_pairs_safety_wit_28 : count_pairs_safety_wit_28.
Axiom proof_of_count_pairs_safety_wit_29 : count_pairs_safety_wit_29.
Axiom proof_of_count_pairs_safety_wit_30 : count_pairs_safety_wit_30.
Axiom proof_of_count_pairs_safety_wit_31 : count_pairs_safety_wit_31.
Axiom proof_of_count_pairs_safety_wit_32 : count_pairs_safety_wit_32.
Axiom proof_of_count_pairs_safety_wit_33 : count_pairs_safety_wit_33.
Axiom proof_of_count_pairs_safety_wit_34 : count_pairs_safety_wit_34.
Axiom proof_of_count_pairs_safety_wit_35 : count_pairs_safety_wit_35.
Axiom proof_of_count_pairs_safety_wit_36 : count_pairs_safety_wit_36.
Axiom proof_of_count_pairs_entail_wit_1 : count_pairs_entail_wit_1.
Axiom proof_of_count_pairs_entail_wit_2 : count_pairs_entail_wit_2.
Axiom proof_of_count_pairs_entail_wit_3 : count_pairs_entail_wit_3.
Axiom proof_of_count_pairs_entail_wit_4_1 : count_pairs_entail_wit_4_1.
Axiom proof_of_count_pairs_entail_wit_4_2 : count_pairs_entail_wit_4_2.
Axiom proof_of_count_pairs_entail_wit_5 : count_pairs_entail_wit_5.
Axiom proof_of_count_pairs_entail_wit_6 : count_pairs_entail_wit_6.
Axiom proof_of_count_pairs_entail_wit_7_1 : count_pairs_entail_wit_7_1.
Axiom proof_of_count_pairs_entail_wit_7_2 : count_pairs_entail_wit_7_2.
Axiom proof_of_count_pairs_entail_wit_8 : count_pairs_entail_wit_8.
Axiom proof_of_count_pairs_return_wit_1 : count_pairs_return_wit_1.
Axiom proof_of_count_pairs_partial_solve_wit_1 : count_pairs_partial_solve_wit_1.
Axiom proof_of_count_pairs_partial_solve_wit_2 : count_pairs_partial_solve_wit_2.
Axiom proof_of_count_pairs_partial_solve_wit_3 : count_pairs_partial_solve_wit_3.
Axiom proof_of_count_pairs_partial_solve_wit_4 : count_pairs_partial_solve_wit_4.
Axiom proof_of_count_pairs_partial_solve_wit_5 : count_pairs_partial_solve_wit_5.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12_pure : solver_partial_solve_wit_12_pure.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.

End VC_Correct.
