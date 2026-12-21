From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Export P063_1569D_inconvenient_pairs_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib.
Require Import AUXLib.MonotonicList.
Module Export ProgramPredicates := P063_1569D_inconvenient_pairs_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End solver.
Module count_pairs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End count_pairs.
Module sort_items.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End sort_items.
Module sift_items.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End sift_items.
Module item_less.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End item_less.
Module strip.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End strip.
End Specs.

Module FnPtrSpec.
Module solver.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End WithCEnv.
End solver.
Module count_pairs.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "count_pairs" ) ) Specs.count_pairs.default.
End WithCEnv.
End count_pairs.
Module sort_items.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_items" ) ) Specs.sort_items.default.
End WithCEnv.
End sort_items.
Module sift_items.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sift_items" ) ) Specs.sift_items.default.
End WithCEnv.
End sift_items.
Module item_less.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "item_less" ) ) Specs.item_less.default.
End WithCEnv.
End item_less.
Module strip.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "strip" ) ) Specs.strip.default.
End WithCEnv.
End strip.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
