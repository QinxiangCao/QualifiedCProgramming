From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2827 Require Export worms_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2827.worms_lib.
Module Export ProgramPredicates := worms_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module earthworms.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (original: (@list Z)),
HoareFun ([i32; i32; i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as q), ((_ as u), ((_ as v), ((_ as maximum), ((_ as initial), ((_ as frequency), ((_ as left), ((_ as right), ((_ as cut), (_ as final)))))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 7000000) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= 200) ”
  &&  “ (0 < u) ”
  &&  “ (u < v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= 100000000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (original) (0))) /\ (((@Znth Z) (t) (original) (0)) <= maximum))) ”
  &&  (IntArray.full initial n original )
  **  (IntArray.undef_full frequency (maximum + 1 ) )
  **  (IntArray.undef_full left m )
  **  (IntArray.undef_full right m )
  **  (IntArray.undef_full cut m )
  **  (IntArray.undef_full final (n + m ) )))
  (fun '((_ as n), ((_ as m), ((_ as q), ((_ as u), ((_ as v), ((_ as maximum), ((_ as initial), ((_ as frequency), ((_ as left), ((_ as right), ((_ as cut), (_ as final)))))))))))) (_ : unit) =>
  (EX (xs: (@list Z))  (fr: (@list Z))  (ls: (@list Z))  (rs: (@list Z))  (cs: (@list Z))  (fs: (@list Z)) ,
  “ (WormResult original q u v cs fs ) ”
  &&  (IntArray.full initial n xs )
  **  (IntArray.full frequency (maximum + 1 ) fr )
  **  (IntArray.full left m ls )
  **  (IntArray.full right m rs )
  **  (IntArray.full cut m cs )
  **  (IntArray.full final (n + m ) fs )))
  F.
End WithCEnv.
End earthworms.
Module worm_battle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([i32; i32; i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as m), ((_ as q), ((_ as u), ((_ as v), ((_ as initial), ((_ as left), ((_ as right), ((_ as cut), (_ as final)))))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 7000000) ”
  &&  “ (0 <= q) ”
  &&  “ (q <= 200) ”
  &&  “ (0 < u) ”
  &&  “ (u < v) ”
  &&  “ (v <= 1000000000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (xs) (0))) /\ (((@Znth Z) (t) (xs) (0)) <= 100000000))) ”
  &&  “ (decreasing xs ) ”
  &&  (IntArray.full initial n xs )
  **  (IntArray.undef_full left m )
  **  (IntArray.undef_full right m )
  **  (IntArray.undef_full cut m )
  **  (IntArray.undef_full final (n + m ) )))
  (fun '((_ as n), ((_ as m), ((_ as q), ((_ as u), ((_ as v), ((_ as initial), ((_ as left), ((_ as right), ((_ as cut), (_ as final)))))))))) (_ : unit) =>
  (EX (ls: (@list Z))  (rs: (@list Z))  (cs: (@list Z))  (fs: (@list Z)) ,
  “ (WormResult xs q u v cs fs ) ”
  &&  (IntArray.full initial n xs )
  **  (IntArray.full left m ls )
  **  (IntArray.full right m rs )
  **  (IntArray.full cut m cs )
  **  (IntArray.full final (n + m ) fs )))
  F.
End WithCEnv.
End worm_battle.
Module largest_source.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32], i32)%ctype
  (fun '((_ as a), ((_ as b), (_ as c))) =>
  (TT && emp ))
  (fun '((_ as a), ((_ as b), (_ as c))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ (b <= a) ”
  &&  “ (c <= a) ”
  &&  emp)
(orp
  (“ (retval = 1) ”
  &&  “ (a <= b) ”
  &&  “ (c <= b) ”
  &&  emp)
  (“ (retval = 2) ”
  &&  “ (a <= c) ”
  &&  “ (b <= c) ”
  &&  emp))))
  F.
End WithCEnv.
End largest_source.
Module sort_worms.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (xs: (@list Z)),
HoareFun ([i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as n), ((_ as maximum), ((_ as initial), (_ as frequency)))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= 100000000) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (xs) (0))) /\ (((@Znth Z) (t) (xs) (0)) <= maximum))) ”
  &&  (IntArray.full initial n xs )
  **  (IntArray.undef_full frequency (maximum + 1 ) )))
  (fun '((_ as n), ((_ as maximum), ((_ as initial), (_ as frequency)))) (_ : unit) =>
  (EX (ys: (@list Z))  (fs: (@list Z)) ,
  “ (Permutation xs ys ) ”
  &&  “ (decreasing ys ) ”
  &&  “ forall (t : Z), (((0 <= t) /\ (t < n)) -> ((0 <= ((@Znth Z) (t) (ys) (0))) /\ (((@Znth Z) (t) (ys) (0)) <= maximum))) ”
  &&  “ forall (x : Z), (((0 <= x) /\ (x <= maximum)) -> (((@Znth Z) (x) (fs) (0)) = 0)) ”
  &&  (IntArray.full initial n ys )
  **  (IntArray.full frequency (maximum + 1 ) fs )))
  F.
End WithCEnv.
End sort_worms.
End Specs.

Module FnPtrSpec.
Module earthworms.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "earthworms" ) ) Specs.earthworms.default.
End WithCEnv.
End earthworms.
Module worm_battle.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "worm_battle" ) ) Specs.worm_battle.default.
End WithCEnv.
End worm_battle.
Module largest_source.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "largest_source" ) ) Specs.largest_source.default.
End WithCEnv.
End largest_source.
Module sort_worms.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_worms" ) ) Specs.sort_worms.default.
End WithCEnv.
End sort_worms.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
