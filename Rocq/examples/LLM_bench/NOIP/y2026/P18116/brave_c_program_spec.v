From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2026.P18116 Require Export brave_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2026.P18116.brave_lib.
Module Export ProgramPredicates := brave_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module finish_challenge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i64;  * i64;  * i64;  * i32;  * i32; i32; i64; i32; i64], i64)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (x: (@list Z)),
ALL (p: (@list Z)),
ALL (rq: (@list Z)),
ALL (lq: (@list Z)),
ALL (nr: (@list Z)),
ALL (nl: (@list Z)),
HoareFun ([i32;  * i32;  * i64;  * i64;  * i64;  * i32;  * i32; i32; i64; i32; i64], i64)%ctype
  (fun '((_ as n), ((_ as coordinate), ((_ as prefix), ((_ as right_requirement), ((_ as left_requirement), ((_ as next_right), ((_ as next_left), ((_ as maximum_attack), ((_ as power), ((_ as origin), (_ as remaining))))))))))) =>
  (“ (((@Zlength Z) (a)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (x)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (p)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (rq)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lq)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (nr)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (nl)) = (n + 2 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (1 <= maximum_attack) ”
  &&  “ (maximum_attack <= 1000000000) ”
  &&  “ (1 <= power) ”
  &&  “ (power <= 1000000000) ”
  &&  “ ((-1000000000) <= origin) ”
  &&  “ (origin <= 1000000000) ”
  &&  “ (1 <= remaining) ”
  &&  “ (remaining <= 1000000000000000) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (a) (0))) /\ (((@Znth Z) (k) (a) (0)) <= 1000000000))) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> (((-1000000000) <= ((@Znth Z) (k) (x) (0))) /\ (((@Znth Z) (k) (x) (0)) <= 1000000000))) ”
  &&  “ (mono_inc ((@sublist Z) (1) ((n + 1 )) (x)) ) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> (origin <> ((@Znth Z) (k) (x) (0)))) ”
  &&  “ (DungeonTables a p rq lq nr nl n maximum_attack ) ”
  &&  (IntArray.full coordinate (n + 2 ) x )
  **  (Int64Array.full prefix (n + 2 ) p )
  **  (Int64Array.full right_requirement (n + 2 ) rq )
  **  (Int64Array.full left_requirement (n + 2 ) lq )
  **  (IntArray.full next_right (n + 2 ) nr )
  **  (IntArray.full next_left (n + 2 ) nl )))
  (fun '((_ as n), ((_ as coordinate), ((_ as prefix), ((_ as right_requirement), ((_ as left_requirement), ((_ as next_right), ((_ as next_left), ((_ as maximum_attack), ((_ as power), ((_ as origin), (_ as remaining))))))))))) retval =>
  (“ (BraveResult n a x power origin remaining retval ) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 500001000000000) ”
  &&  (IntArray.full coordinate (n + 2 ) x )
  **  (Int64Array.full prefix (n + 2 ) p )
  **  (Int64Array.full right_requirement (n + 2 ) rq )
  **  (Int64Array.full left_requirement (n + 2 ) lq )
  **  (IntArray.full next_right (n + 2 ) nr )
  **  (IntArray.full next_left (n + 2 ) nl )))
  F.
End WithCEnv.
End finish_challenge.
Module first_left_wall.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([ * i64;  * i32; i32; i64], i32)%ctype :=
  fun F =>
ALL (lq: (@list Z)),
ALL (nl: (@list Z)),
ALL (n: Z),
HoareFun ([ * i64;  * i32; i32; i64], i32)%ctype
  (fun '((_ as left_requirement), ((_ as next_left), ((_ as start), (_ as threshold)))) =>
  (“ (((@Zlength Z) (lq)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (nl)) = (n + 2 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= n) ”
  &&  “ ((-1000000000000000) <= threshold) ”
  &&  “ (threshold <= 1000000000000000) ”
  &&  “ (LeftGreater lq nl n 1 n ) ”
  &&  (Int64Array.full left_requirement (n + 2 ) lq )
  **  (IntArray.full next_left (n + 2 ) nl )))
  (fun '((_ as left_requirement), ((_ as next_left), ((_ as start), (_ as threshold)))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= start) ”
  &&  “ ((0 < retval) -> (threshold < ((@Znth Z) (retval) (lq) (0)))) ”
  &&  “ forall (k : Z), (((retval < k) /\ (k <= start)) -> (((@Znth Z) (k) (lq) (0)) <= threshold)) ”
  &&  “ (LeftGreater lq nl n 1 n ) ”
  &&  “ (((@Zlength Z) (lq)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (nl)) = (n + 2 )) ”
  &&  (Int64Array.full left_requirement (n + 2 ) lq )
  **  (IntArray.full next_left (n + 2 ) nl )))
  F.
End WithCEnv.
End first_left_wall.
Module first_right_wall.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i64;  * i32; i32; i64], i32)%ctype :=
  fun F =>
ALL (rq: (@list Z)),
ALL (nr: (@list Z)),
HoareFun ([i32;  * i64;  * i32; i32; i64], i32)%ctype
  (fun '((_ as n), ((_ as right_requirement), ((_ as next_right), ((_ as start), (_ as threshold))))) =>
  (“ (((@Zlength Z) (rq)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (nr)) = (n + 2 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= (n + 1 )) ”
  &&  “ ((-1000000000000000) <= threshold) ”
  &&  “ (threshold <= 1000000000000000) ”
  &&  “ (RightGreater rq nr n 1 n ) ”
  &&  (Int64Array.full right_requirement (n + 2 ) rq )
  **  (IntArray.full next_right (n + 2 ) nr )))
  (fun '((_ as n), ((_ as right_requirement), ((_ as next_right), ((_ as start), (_ as threshold))))) retval =>
  (“ (start <= retval) ”
  &&  “ (retval <= (n + 1 )) ”
  &&  “ ((retval <= n) -> (threshold < ((@Znth Z) (retval) (rq) (0)))) ”
  &&  “ forall (k : Z), (((start <= k) /\ (k < retval)) -> (((@Znth Z) (k) (rq) (0)) <= threshold)) ”
  &&  “ (RightGreater rq nr n 1 n ) ”
  &&  “ (((@Zlength Z) (rq)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (nr)) = (n + 2 )) ”
  &&  (Int64Array.full right_requirement (n + 2 ) rq )
  **  (IntArray.full next_right (n + 2 ) nr )))
  F.
End WithCEnv.
End first_right_wall.
Module coordinate_rank.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32; i64], i32)%ctype :=
  fun F =>
ALL (x: (@list Z)),
HoareFun ([i32;  * i32; i64], i32)%ctype
  (fun '((_ as n), ((_ as coordinate), (_ as position))) =>
  (“ (((@Zlength Z) (x)) = (n + 2 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ ((-1000001000000001) <= position) ”
  &&  “ (position <= 1000001000000000) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> (((-1000000000) <= ((@Znth Z) (k) (x) (0))) /\ (((@Znth Z) (k) (x) (0)) <= 1000000000))) ”
  &&  “ (mono_inc ((@sublist Z) (1) ((n + 1 )) (x)) ) ”
  &&  (IntArray.full coordinate (n + 2 ) x )))
  (fun '((_ as n), ((_ as coordinate), (_ as position))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= retval)) -> (((@Znth Z) (k) (x) (0)) <= position)) ”
  &&  “ forall (k : Z), (((retval < k) /\ (k <= n)) -> (position < ((@Znth Z) (k) (x) (0)))) ”
  &&  “ (((@Zlength Z) (x)) = (n + 2 )) ”
  &&  (IntArray.full coordinate (n + 2 ) x )))
  F.
End WithCEnv.
End coordinate_rank.
Module prepare_dungeon.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32;  * i32;  * i64;  * i64;  * i64;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (a: (@list Z)),
ALL (p0: (@list Z)),
ALL (rq0: (@list Z)),
ALL (lq0: (@list Z)),
ALL (nr0: (@list Z)),
ALL (nl0: (@list Z)),
ALL (st0: (@list Z)),
HoareFun ([i32;  * i32;  * i64;  * i64;  * i64;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as n), ((_ as attack), ((_ as prefix), ((_ as right_requirement), ((_ as left_requirement), ((_ as next_right), ((_ as next_left), (_ as stack)))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 500000) ”
  &&  “ (((@Zlength Z) (a)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (p0)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (rq0)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (lq0)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (nr0)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (nl0)) = (n + 2 )) ”
  &&  “ (((@Zlength Z) (st0)) = (n + 2 )) ”
  &&  “ forall (k : Z), (((1 <= k) /\ (k <= n)) -> ((1 <= ((@Znth Z) (k) (a) (0))) /\ (((@Znth Z) (k) (a) (0)) <= 1000000000))) ”
  &&  (IntArray.full attack (n + 2 ) a )
  **  (Int64Array.full prefix (n + 2 ) p0 )
  **  (Int64Array.full right_requirement (n + 2 ) rq0 )
  **  (Int64Array.full left_requirement (n + 2 ) lq0 )
  **  (IntArray.full next_right (n + 2 ) nr0 )
  **  (IntArray.full next_left (n + 2 ) nl0 )
  **  (IntArray.full stack (n + 2 ) st0 )))
  (fun '((_ as n), ((_ as attack), ((_ as prefix), ((_ as right_requirement), ((_ as left_requirement), ((_ as next_right), ((_ as next_left), (_ as stack)))))))) retval =>
  (EX (p: (@list Z))  (rq: (@list Z))  (lq: (@list Z))  (nr: (@list Z))  (nl: (@list Z))  (st: (@list Z)) ,
  “ (DungeonTables a p rq lq nr nl n retval ) ”
  &&  “ (1 <= retval) ”
  &&  “ (retval <= 1000000000) ”
  &&  (IntArray.full attack (n + 2 ) a )
  **  (Int64Array.full prefix (n + 2 ) p )
  **  (Int64Array.full right_requirement (n + 2 ) rq )
  **  (Int64Array.full left_requirement (n + 2 ) lq )
  **  (IntArray.full next_right (n + 2 ) nr )
  **  (IntArray.full next_left (n + 2 ) nl )
  **  (IntArray.full stack (n + 2 ) st )))
  F.
End WithCEnv.
End prepare_dungeon.
End Specs.

Module FnPtrSpec.
Module finish_challenge.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "finish_challenge" ) ) Specs.finish_challenge.default.
End WithCEnv.
End finish_challenge.
Module first_left_wall.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "first_left_wall" ) ) Specs.first_left_wall.default.
End WithCEnv.
End first_left_wall.
Module first_right_wall.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "first_right_wall" ) ) Specs.first_right_wall.default.
End WithCEnv.
End first_right_wall.
Module coordinate_rank.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "coordinate_rank" ) ) Specs.coordinate_rank.default.
End WithCEnv.
End coordinate_rank.
Module prepare_dungeon.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "prepare_dungeon" ) ) Specs.prepare_dungeon.default.
End WithCEnv.
End prepare_dungeon.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
