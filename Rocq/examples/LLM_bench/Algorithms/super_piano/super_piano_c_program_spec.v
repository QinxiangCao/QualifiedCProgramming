From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.super_piano Require Export super_piano_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.super_piano.super_piano_lib.
Module Export ProgramPredicates := super_piano_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module superPiano.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32; i32], i64)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32; i32], i64)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as k), ((_ as L), (_ as R_2))))) =>
  (EX (ps: (@list Z))  (ans: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= n) ”
  &&  “ (1 <= k) ”
  &&  “ (((n + k ) + 1 ) <= 200000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (PrefixSums l ps ) ”
  &&  “ ((@Forall Z) (Z.le (INT_MIN)) ps ) ”
  &&  “ ((@Forall Z) (Z.ge (INT_MAX)) ps ) ”
  &&  “ (SuperPianoAnswerByPrefix ps n L R_2 k ans ) ”
  &&  “ ((INT64_MIN) <= ans) ”
  &&  “ (ans <= INT64_MAX) ”
  &&  “ ((@Forall Z) (Z.le ((-1000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) l ) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), ((_ as n), ((_ as k), ((_ as L), (_ as R_2))))) retval =>
  (EX (ps_2: (@list Z)) ,
  “ (PrefixSums l ps_2 ) ”
  &&  “ (SuperPianoAnswerByPrefix ps_2 n L R_2 k retval ) ”
  &&  (IntArray.full arr n l )))
  F.
End WithCEnv.
End superPiano.
Module piano_prefix_at.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
HoareFun ([ * i32; i32; i32], i32)%ctype
  (fun '((_ as pre), ((_ as len), (_ as index))) =>
  (“ (0 <= index) ”
  &&  “ (index < len) ”
  &&  (IntArray.full pre len ps )))
  (fun '((_ as pre), ((_ as len), (_ as index))) retval =>
  (“ (retval = (Znth index ps 0)) ”
  &&  (IntArray.full pre len ps )))
  F.
End WithCEnv.
End piano_prefix_at.
Module build_initial_frontier.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
ALL (st_slots: (@list Z)),
HoareFun ([ * i32; i32; i32; i32;  * i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as pre), ((_ as n), ((_ as L), ((_ as R_2), ((_ as st), ((_ as cap), ((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), (_ as heap_best))))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (1 <= L) ”
  &&  “ (L <= R_2) ”
  &&  “ (R_2 <= n) ”
  &&  “ (((n - L ) + 1 ) <= cap) ”
  &&  “ (cap <= 200000) ”
  &&  “ ((@Forall Z) (Z.le ((-100000000))) ps ) ”
  &&  “ ((@Forall Z) (Z.ge (100000000)) ps ) ”
  &&  “ (((@Zlength Z) (ps)) = (n + 1 )) ”
  &&  “ (PianoSparseTable ps st_slots (n + 1 ) ) ”
  &&  (IntArray.full pre (n + 1 ) ps )
  **  (IntArray.full st ((n + 1 ) * 17 ) st_slots )
  **  (IntArray.undef_full heap_value cap )
  **  (IntArray.undef_full heap_start cap )
  **  (IntArray.undef_full heap_lo cap )
  **  (IntArray.undef_full heap_hi cap )
  **  (IntArray.undef_full heap_best cap )))
  (fun '((_ as pre), ((_ as n), ((_ as L), ((_ as R_2), ((_ as st), ((_ as cap), ((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), (_ as heap_best))))))))))) retval =>
  (EX (slots: (@list ((((Z * Z) * Z) * Z) * Z)))  (vals: (@list Z))  (starts: (@list Z))  (los: (@list Z))  (his: (@list Z))  (bests: (@list Z)) ,
  “ (retval = ((n - L ) + 1 )) ”
  &&  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) (slots)) = cap) ”
  &&  “ (NodeArrays slots vals starts los his bests ) ”
  &&  “ (NodeHeapState slots retval ) ”
  &&  “ (InitialFrontierState ps n L R_2 ((@sublist ((((Z * Z) * Z) * Z) * Z)) (0) (retval) (slots)) ) ”
  &&  (IntArray.full pre (n + 1 ) ps )
  **  (IntArray.full st ((n + 1 ) * 17 ) st_slots )
  **  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  F.
End WithCEnv.
End build_initial_frontier.
Module frontier_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32; i32; i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32; i32; i32; i32; i32; i32], void)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), ((_ as size), ((_ as value), ((_ as start), ((_ as lo), ((_ as hi), (_ as best)))))))))))) =>
  (“ (0 <= size) ”
  &&  “ (size < cap) ”
  &&  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), ((_ as size), ((_ as value), ((_ as start), ((_ as lo), ((_ as hi), (_ as best)))))))))))) (_ : unit) =>
  (EX (slots_out: (@list ((((Z * Z) * Z) * Z) * Z)))  (vals_out: (@list Z))  (starts_out: (@list Z))  (los_out: (@list Z))  (his_out: (@list Z))  (bests_out: (@list Z)) ,
  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) (slots_out)) = cap) ”
  &&  “ (NodeArrays slots_out vals_out starts_out los_out his_out bests_out ) ”
  &&  “ (NodeHeapState slots_out (size + 1 ) ) ”
  &&  “ (FrontierPushFields (PianoNodes (vals) (starts) (los) (his) (bests)) size value start lo hi best slots_out ) ”
  &&  (IntArray.full heap_value cap vals_out )
  **  (IntArray.full heap_start cap starts_out )
  **  (IntArray.full heap_lo cap los_out )
  **  (IntArray.full heap_hi cap his_out )
  **  (IntArray.full heap_best cap bests_out )))
  F.
End WithCEnv.
End frontier_push.
Module frontier_pop_only.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) =>
  (“ (0 < size) ”
  &&  “ (size <= cap) ”
  &&  “ (cap <= 200000) ”
  &&  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) (_ : unit) =>
  (EX (slots_out: (@list ((((Z * Z) * Z) * Z) * Z)))  (vals_out: (@list Z))  (starts_out: (@list Z))  (los_out: (@list Z))  (his_out: (@list Z))  (bests_out: (@list Z)) ,
  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) (slots_out)) = cap) ”
  &&  “ (NodeArrays slots_out vals_out starts_out los_out his_out bests_out ) ”
  &&  “ (NodeHeapState slots_out (size - 1 ) ) ”
  &&  “ (FrontierPopTop (PianoNodes (vals) (starts) (los) (his) (bests)) size slots_out ) ”
  &&  (IntArray.full heap_value cap vals_out )
  **  (IntArray.full heap_start cap starts_out )
  **  (IntArray.full heap_lo cap los_out )
  **  (IntArray.full heap_hi cap his_out )
  **  (IntArray.full heap_best cap bests_out )))
  F.
End WithCEnv.
End frontier_pop_only.
Module frontier_top_best.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) =>
  (“ (0 < size) ”
  &&  “ (size <= cap) ”
  &&  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) retval =>
  (“ (retval = (heap_top_best ((PianoNodes (vals) (starts) (los) (his) (bests))))) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  F.
End WithCEnv.
End frontier_top_best.
Module frontier_top_hi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) =>
  (“ (0 < size) ”
  &&  “ (size <= cap) ”
  &&  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) retval =>
  (“ (retval = (heap_top_hi ((PianoNodes (vals) (starts) (los) (his) (bests))))) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  F.
End WithCEnv.
End frontier_top_hi.
Module frontier_top_lo.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) =>
  (“ (0 < size) ”
  &&  “ (size <= cap) ”
  &&  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) retval =>
  (“ (retval = (heap_top_lo ((PianoNodes (vals) (starts) (los) (his) (bests))))) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  F.
End WithCEnv.
End frontier_top_lo.
Module frontier_top_start.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) =>
  (“ (0 < size) ”
  &&  “ (size <= cap) ”
  &&  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) retval =>
  (“ (retval = (heap_top_start ((PianoNodes (vals) (starts) (los) (his) (bests))))) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  F.
End WithCEnv.
End frontier_top_start.
Module frontier_top_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) =>
  (“ (0 < size) ”
  &&  “ (size <= cap) ”
  &&  “ (((@Zlength ((((Z * Z) * Z) * Z) * Z)) ((PianoNodes (vals) (starts) (los) (his) (bests)))) = cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), (_ as size))))))) retval =>
  (“ (retval = (heap_top_value ((PianoNodes (vals) (starts) (los) (his) (bests))))) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  “ (NodeHeapState (PianoNodes (vals) (starts) (los) (his) (bests)) size ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  F.
End WithCEnv.
End frontier_top_value.
Module piano_swap_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), ((_ as a), (_ as b)))))))) =>
  (“ (0 <= a) ”
  &&  “ (a < cap) ”
  &&  “ (0 <= b) ”
  &&  “ (b < cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), ((_ as a), (_ as b)))))))) (_ : unit) =>
  (EX (vals_out: (@list Z))  (starts_out: (@list Z))  (los_out: (@list Z))  (his_out: (@list Z))  (bests_out: (@list Z)) ,
  “ (NodeArrays (PianoSwap ((PianoNodes (vals) (starts) (los) (his) (bests))) (a) (b)) vals_out starts_out los_out his_out bests_out ) ”
  &&  (IntArray.full heap_value cap vals_out )
  **  (IntArray.full heap_start cap starts_out )
  **  (IntArray.full heap_lo cap los_out )
  **  (IntArray.full heap_hi cap his_out )
  **  (IntArray.full heap_best cap bests_out )))
  F.
End WithCEnv.
End piano_swap_node.
Module piano_set_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32; i32; i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (vals: (@list Z)),
ALL (starts: (@list Z)),
ALL (los: (@list Z)),
ALL (his: (@list Z)),
ALL (bests: (@list Z)),
HoareFun ([ * i32;  * i32;  * i32;  * i32;  * i32; i32; i32; i32; i32; i32; i32; i32], void)%ctype
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), ((_ as index), ((_ as value), ((_ as start), ((_ as lo), ((_ as hi), (_ as best)))))))))))) =>
  (“ (0 <= index) ”
  &&  “ (index < cap) ”
  &&  “ (NodeArrays (PianoNodes (vals) (starts) (los) (his) (bests)) vals starts los his bests ) ”
  &&  (IntArray.full heap_value cap vals )
  **  (IntArray.full heap_start cap starts )
  **  (IntArray.full heap_lo cap los )
  **  (IntArray.full heap_hi cap his )
  **  (IntArray.full heap_best cap bests )))
  (fun '((_ as heap_value), ((_ as heap_start), ((_ as heap_lo), ((_ as heap_hi), ((_ as heap_best), ((_ as cap), ((_ as index), ((_ as value), ((_ as start), ((_ as lo), ((_ as hi), (_ as best)))))))))))) (_ : unit) =>
  (EX (vals_out: (@list Z))  (starts_out: (@list Z))  (los_out: (@list Z))  (his_out: (@list Z))  (bests_out: (@list Z)) ,
  “ (NodeArrays ((@replace_Znth ((((Z * Z) * Z) * Z) * Z)) (index) ((mkNode (value) (start) (lo) (hi) (best))) ((PianoNodes (vals) (starts) (los) (his) (bests)))) vals_out starts_out los_out his_out bests_out ) ”
  &&  (IntArray.full heap_value cap vals_out )
  **  (IntArray.full heap_start cap starts_out )
  **  (IntArray.full heap_lo cap los_out )
  **  (IntArray.full heap_hi cap his_out )
  **  (IntArray.full heap_best cap bests_out )))
  F.
End WithCEnv.
End piano_set_node.
Module query_argmax.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
ALL (st_slots: (@list Z)),
HoareFun ([ * i32; i32;  * i32; i32; i32], i32)%ctype
  (fun '((_ as pre), ((_ as len), ((_ as st), ((_ as lo), (_ as hi))))) =>
  (“ (1 <= len) ”
  &&  “ (len <= 100001) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi < len) ”
  &&  “ (PianoSparseTable ps st_slots len ) ”
  &&  (IntArray.full pre len ps )
  **  (IntArray.full st (len * 17 ) st_slots )))
  (fun '((_ as pre), ((_ as len), ((_ as st), ((_ as lo), (_ as hi))))) retval =>
  (“ (lo <= retval) ”
  &&  “ (retval <= hi) ”
  &&  “ (RangeArgmax ps lo hi retval ) ”
  &&  (IntArray.full pre len ps )
  **  (IntArray.full st (len * 17 ) st_slots )))
  F.
End WithCEnv.
End query_argmax.
Module build_sparse_argmax.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (ps: (@list Z)),
HoareFun ([ * i32; i32;  * i32], void)%ctype
  (fun '((_ as pre), ((_ as len), (_ as st))) =>
  (“ (1 <= len) ”
  &&  “ (len <= 100001) ”
  &&  (IntArray.full pre len ps )
  **  (IntArray.undef_full st (len * 17 ) )))
  (fun '((_ as pre), ((_ as len), (_ as st))) (_ : unit) =>
  (EX (table: (@list Z)) ,
  “ (PianoSparseTable ps table len ) ”
  &&  (IntArray.full pre len ps )
  **  (IntArray.full st (len * 17 ) table )))
  F.
End WithCEnv.
End build_sparse_argmax.
Module build_prefix.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32;  * i32], void)%ctype
  (fun '((_ as arr), ((_ as n), (_ as pre))) =>
  (EX (ps: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (PrefixSums l ps ) ”
  &&  “ ((@Forall Z) (Z.le (INT_MIN)) ps ) ”
  &&  “ ((@Forall Z) (Z.ge (INT_MAX)) ps ) ”
  &&  “ ((@Forall Z) (Z.le ((-1000))) l ) ”
  &&  “ ((@Forall Z) (Z.ge (1000)) l ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.undef_full pre (n + 1 ) )))
  (fun '((_ as arr), ((_ as n), (_ as pre))) (_ : unit) =>
  (EX (ps_2: (@list Z)) ,
  “ (PrefixSums l ps_2 ) ”
  &&  (IntArray.full arr n l )
  **  (IntArray.full pre (n + 1 ) ps_2 )))
  F.
End WithCEnv.
End build_prefix.
End Specs.

Module FnPtrSpec.
Module superPiano.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "superPiano" ) ) Specs.superPiano.default.
End WithCEnv.
End superPiano.
Module piano_prefix_at.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "piano_prefix_at" ) ) Specs.piano_prefix_at.default.
End WithCEnv.
End piano_prefix_at.
Module build_initial_frontier.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_initial_frontier" ) ) Specs.build_initial_frontier.default.
End WithCEnv.
End build_initial_frontier.
Module frontier_push.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "frontier_push" ) ) Specs.frontier_push.default.
End WithCEnv.
End frontier_push.
Module frontier_pop_only.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "frontier_pop_only" ) ) Specs.frontier_pop_only.default.
End WithCEnv.
End frontier_pop_only.
Module frontier_top_best.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "frontier_top_best" ) ) Specs.frontier_top_best.default.
End WithCEnv.
End frontier_top_best.
Module frontier_top_hi.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "frontier_top_hi" ) ) Specs.frontier_top_hi.default.
End WithCEnv.
End frontier_top_hi.
Module frontier_top_lo.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "frontier_top_lo" ) ) Specs.frontier_top_lo.default.
End WithCEnv.
End frontier_top_lo.
Module frontier_top_start.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "frontier_top_start" ) ) Specs.frontier_top_start.default.
End WithCEnv.
End frontier_top_start.
Module frontier_top_value.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "frontier_top_value" ) ) Specs.frontier_top_value.default.
End WithCEnv.
End frontier_top_value.
Module piano_swap_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "piano_swap_node" ) ) Specs.piano_swap_node.default.
End WithCEnv.
End piano_swap_node.
Module piano_set_node.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "piano_set_node" ) ) Specs.piano_set_node.default.
End WithCEnv.
End piano_set_node.
Module query_argmax.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "query_argmax" ) ) Specs.query_argmax.default.
End WithCEnv.
End query_argmax.
Module build_sparse_argmax.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_sparse_argmax" ) ) Specs.build_sparse_argmax.default.
End WithCEnv.
End build_sparse_argmax.
Module build_prefix.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "build_prefix" ) ) Specs.build_prefix.default.
End WithCEnv.
End build_prefix.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
