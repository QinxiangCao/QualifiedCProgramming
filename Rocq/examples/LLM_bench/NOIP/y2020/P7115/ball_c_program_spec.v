From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.NOIP.y2020.P7115 Require Export ball_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2020.P7115.ball_lib.
Module Export ProgramPredicates := ball_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module solve_ball_game.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
ALL (b0: (@list (@list Z))),
ALL (log0: (@list (@list Z))),
ALL (h0: (@list Z)),
ALL (old_capacity: Z),
ALL (old_empty: Z),
ALL (old_count: Z),
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as n), (_ as m)) =>
  (“ (2 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (2 <= m) ”
  &&  “ (m <= 400) ”
  &&  “ (((@Zlength (@list Z)) (b0)) = 52) ”
  &&  “ (((@Zlength Z) (h0)) = 52) ”
  &&  “ forall (p : Z), (((0 <= p) /\ (p < 52)) -> (((@Zlength Z) (((@Znth (@list Z)) (p) (b0) ((@nil Z))))) = 400)) ”
  &&  “ forall (p : Z), forall (j : Z), (((((1 <= p) /\ (p <= n)) /\ (0 <= j)) /\ (j < m)) -> ((1 <= ((@Znth Z) (j) (((@Znth (@list Z)) (p) (b0) ((@nil Z)))) (0))) /\ (((@Znth Z) (j) (((@Znth (@list Z)) (p) (b0) ((@nil Z)))) (0)) <= n))) ”
  &&  “ forall (c : Z), (((1 <= c) /\ (c <= n)) -> ((BallMultiplicity (c) (((@concat Z) (((@sublist (@list Z)) (1) ((n + 1 )) ((BallStacks (b0) ((BallInitialHeights (n) (m) (h0)))))))))) = m)) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  ((( &( "capacity" ) )) # Int  |-> old_capacity)
  **  ((( &( "empty_pole" ) )) # Int  |-> old_empty)
  **  ((( &( "move_count" ) )) # Int  |-> old_count)
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b0 )
  **  (IntArray.full ( &( "height" ) ) 52 h0 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log0 )))
  (fun '((_ as n), (_ as m)) retval =>
  (EX (b1: (@list (@list Z)))  (h1: (@list Z))  (log1: (@list (@list Z)))  (e1: Z) ,
  “ (BallGameSpec n m (BallStacks (b0) ((BallInitialHeights (n) (m) (h0)))) retval log1 b1 h1 ) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  “ (((@Zlength (@list Z)) (log1)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log1) ((@nil Z))))) = 2)) ”
  &&  ((( &( "capacity" ) )) # Int  |-> m)
  **  ((( &( "empty_pole" ) )) # Int  |-> e1)
  **  ((( &( "move_count" ) )) # Int  |-> retval)
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b1 )
  **  (IntArray.full ( &( "height" ) ) 52 h1 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log1 )))
  F.
End WithCEnv.
End solve_ball_game.
Module sort_colors.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (m: Z),
ALL (k0: Z),
ALL (e0: Z),
ALL (ps: (@list Z)),
ALL (h0: (@list Z)),
ALL (b0: (@list (@list Z))),
ALL (log0: (@list (@list Z))),
HoareFun ([i32; i32;  * i32], void)%ctype
  (fun '((_ as low), ((_ as high), (_ as poles))) =>
  (“ (2 <= m) ”
  &&  “ (m <= 400) ”
  &&  “ (1 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high <= 50) ”
  &&  “ (0 <= k0) ”
  &&  “ ((k0 + (BallSortBudget (m) (low) (high)) ) <= BallLogCapacity) ”
  &&  “ (1 <= e0) ”
  &&  “ (e0 <= (50 + 1 )) ”
  &&  “ (((@Zlength Z) (ps)) = ((high - low ) + 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((high - low ) + 1 ))) -> ((1 <= ((@Znth Z) (j) (ps) (0))) /\ (((@Znth Z) (j) (ps) (0)) <= (50 + 1 )))) ”
  &&  “ (BallStorage b0 h0 ) ”
  &&  “ (BallRegionHeights m ((@app Z) (ps) (((@cons Z) (e0) ((@nil Z))))) e0 h0 ) ”
  &&  “ (BallRegion m low high ((@app Z) (ps) (((@cons Z) (e0) ((@nil Z))))) e0 (BallStacks (b0) (h0)) ) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  (IntArray.full poles ((high - low ) + 1 ) ps )
  **  (IntArray.undef_seg poles ((high - low ) + 1 ) 50 )
  **  ((( &( "capacity" ) )) # Int  |-> m)
  **  ((( &( "empty_pole" ) )) # Int  |-> e0)
  **  ((( &( "move_count" ) )) # Int  |-> k0)
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b0 )
  **  (IntArray.full ( &( "height" ) ) 52 h0 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log0 )))
  (fun '((_ as low), ((_ as high), (_ as poles))) (_ : unit) =>
  (EX (b1: (@list (@list Z)))  (h1: (@list Z))  (log1: (@list (@list Z)))  (k1: Z)  (e1: Z) ,
  “ (k0 <= k1) ”
  &&  “ (k1 <= (k0 + (BallSortBudget (m) (low) (high)) )) ”
  &&  “ (1 <= e1) ”
  &&  “ (e1 <= (50 + 1 )) ”
  &&  “ (BallStorage b1 h1 ) ”
  &&  “ (BallRegionHeights m ((@app Z) (ps) (((@cons Z) (e0) ((@nil Z))))) e1 h1 ) ”
  &&  “ ((@BallFrame Z) ((@app Z) (ps) (((@cons Z) (e0) ((@nil Z))))) h0 h1 ) ”
  &&  “ (BallRegionSolved m low high ((@app Z) (ps) (((@cons Z) (e0) ((@nil Z))))) e1 (BallStacks (b1) (h1)) ) ”
  &&  “ ((@BallFrame (@list Z)) ((@app Z) (ps) (((@cons Z) (e0) ((@nil Z))))) (BallStacks (b0) (h0)) (BallStacks (b1) (h1)) ) ”
  &&  “ (BallRun 50 m (BallStacks (b0) (h0)) ((@sublist (@list Z)) (k0) (k1) (log1)) (BallStacks (b1) (h1)) ) ”
  &&  “ (BallLogIn ((@app Z) (ps) (((@cons Z) (e0) ((@nil Z))))) ((@sublist (@list Z)) (k0) (k1) (log1)) ) ”
  &&  “ (((@sublist (@list Z)) (0) (k0) (log1)) = ((@sublist (@list Z)) (0) (k0) (log0))) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  “ (((@Zlength (@list Z)) (log1)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log1) ((@nil Z))))) = 2)) ”
  &&  (IntArray.undef_full poles 50 )
  **  ((( &( "capacity" ) )) # Int  |-> m)
  **  ((( &( "empty_pole" ) )) # Int  |-> e1)
  **  ((( &( "move_count" ) )) # Int  |-> k1)
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b1 )
  **  (IntArray.full ( &( "height" ) ) 52 h1 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log1 )))
  F.
End WithCEnv.
End sort_colors.
Module separate_pair.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32; i32;  * i32], i32)%ctype :=
  fun F =>
ALL (m: Z),
ALL (k0: Z),
ALL (e: Z),
ALL (b0: (@list (@list Z))),
ALL (h0: (@list Z)),
ALL (log0: (@list (@list Z))),
HoareFun ([i32; i32; i32;  * i32], i32)%ctype
  (fun '((_ as x), ((_ as y), ((_ as middle), (_ as is_left)))) =>
  (“ (2 <= m) ”
  &&  “ (m <= 400) ”
  &&  “ (0 <= k0) ”
  &&  “ ((k0 + (6 * m ) ) <= BallLogCapacity) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= (50 + 1 )) ”
  &&  “ (1 <= y) ”
  &&  “ (y <= (50 + 1 )) ”
  &&  “ (1 <= e) ”
  &&  “ (e <= (50 + 1 )) ”
  &&  “ (x <> y) ”
  &&  “ (x <> e) ”
  &&  “ (y <> e) ”
  &&  “ (1 <= middle) ”
  &&  “ (middle < 50) ”
  &&  “ (BallStorage b0 h0 ) ”
  &&  “ (((@Znth Z) (x) (h0) (0)) = m) ”
  &&  “ (((@Znth Z) (y) (h0) (0)) = m) ”
  &&  “ (((@Znth Z) (e) (h0) (0)) = 0) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  ((is_left) # Int  |->_)
  **  ((( &( "capacity" ) )) # Int  |-> m)
  **  ((( &( "empty_pole" ) )) # Int  |-> e)
  **  ((( &( "move_count" ) )) # Int  |-> k0)
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b0 )
  **  (IntArray.full ( &( "height" ) ) 52 h0 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log0 )))
  (fun '((_ as x), ((_ as y), ((_ as middle), (_ as is_left)))) retval =>
(orp
  (EX (b1: (@list (@list Z)))  (h1: (@list Z))  (log1: (@list (@list Z)))  (k1: Z)  (side: Z) ,
  “ (k0 <= k1) ”
  &&  “ (k1 <= (k0 + (6 * m ) )) ”
  &&  “ (BallStorage b1 h1 ) ”
  &&  “ (h1 = ((@replace_Znth Z) (e) (m) (((@replace_Znth Z) (y) (0) (h0))))) ”
  &&  “ (retval = e) ”
  &&  “ (side = 0) ”
  &&  “ (((@Znth Z) (x) (h1) (0)) = m) ”
  &&  “ (((@Znth Z) (y) (h1) (0)) = 0) ”
  &&  “ (((@Znth Z) (e) (h1) (0)) = m) ”
  &&  “ (BallSide middle side ((@Znth (@list Z)) (e) ((BallStacks (b1) (h1))) ((@nil Z))) ) ”
  &&  “ ((@BallFrame (@list Z)) ((@cons Z) (x) (((@cons Z) (y) (((@cons Z) (e) ((@nil Z))))))) (BallStacks (b0) (h0)) (BallStacks (b1) (h1)) ) ”
  &&  “ (BallRun 50 m (BallStacks (b0) (h0)) ((@sublist (@list Z)) (k0) (k1) (log1)) (BallStacks (b1) (h1)) ) ”
  &&  “ (BallLogIn ((@cons Z) (x) (((@cons Z) (y) (((@cons Z) (e) ((@nil Z))))))) ((@sublist (@list Z)) (k0) (k1) (log1)) ) ”
  &&  “ (((@sublist (@list Z)) (0) (k0) (log1)) = ((@sublist (@list Z)) (0) (k0) (log0))) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  “ (((@Zlength (@list Z)) (log1)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log1) ((@nil Z))))) = 2)) ”
  &&  ((is_left) # Int  |-> side)
  **  ((( &( "capacity" ) )) # Int  |-> m)
  **  ((( &( "empty_pole" ) )) # Int  |-> y)
  **  ((( &( "move_count" ) )) # Int  |-> k1)
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b1 )
  **  (IntArray.full ( &( "height" ) ) 52 h1 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log1 ))
  (EX (b1_2: (@list (@list Z)))  (h1_2: (@list Z))  (log1_2: (@list (@list Z)))  (k1_2: Z)  (side_2: Z) ,
  “ (k0 <= k1_2) ”
  &&  “ (k1_2 <= (k0 + (6 * m ) )) ”
  &&  “ (BallStorage b1_2 h1_2 ) ”
  &&  “ (h1_2 = ((@replace_Znth Z) (e) (m) (((@replace_Znth Z) (y) (0) (h0))))) ”
  &&  “ (retval = e) ”
  &&  “ (side_2 = 1) ”
  &&  “ (((@Znth Z) (x) (h1_2) (0)) = m) ”
  &&  “ (((@Znth Z) (y) (h1_2) (0)) = 0) ”
  &&  “ (((@Znth Z) (e) (h1_2) (0)) = m) ”
  &&  “ (BallSide middle side_2 ((@Znth (@list Z)) (e) ((BallStacks (b1_2) (h1_2))) ((@nil Z))) ) ”
  &&  “ ((@BallFrame (@list Z)) ((@cons Z) (x) (((@cons Z) (y) (((@cons Z) (e) ((@nil Z))))))) (BallStacks (b0) (h0)) (BallStacks (b1_2) (h1_2)) ) ”
  &&  “ (BallRun 50 m (BallStacks (b0) (h0)) ((@sublist (@list Z)) (k0) (k1_2) (log1_2)) (BallStacks (b1_2) (h1_2)) ) ”
  &&  “ (BallLogIn ((@cons Z) (x) (((@cons Z) (y) (((@cons Z) (e) ((@nil Z))))))) ((@sublist (@list Z)) (k0) (k1_2) (log1_2)) ) ”
  &&  “ (((@sublist (@list Z)) (0) (k0) (log1_2)) = ((@sublist (@list Z)) (0) (k0) (log0))) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  “ (((@Zlength (@list Z)) (log1_2)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log1_2) ((@nil Z))))) = 2)) ”
  &&  ((is_left) # Int  |-> side_2)
  **  ((( &( "capacity" ) )) # Int  |-> m)
  **  ((( &( "empty_pole" ) )) # Int  |-> y)
  **  ((( &( "move_count" ) )) # Int  |-> k1_2)
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b1_2 )
  **  (IntArray.full ( &( "height" ) ) 52 h1_2 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log1_2 ))))
  F.
End WithCEnv.
End separate_pair.
Module move_ball.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : naive_C_Rules.Spec ([i32; i32], void)%ctype :=
  fun F =>
ALL (m: Z),
ALL (k: Z),
ALL (e: Z),
ALL (b0: (@list (@list Z))),
ALL (h0: (@list Z)),
ALL (log0: (@list (@list Z))),
HoareFun ([i32; i32], void)%ctype
  (fun '((_ as src), (_ as dst)) =>
  (“ (2 <= m) ”
  &&  “ (m <= 400) ”
  &&  “ (1 <= src) ”
  &&  “ (src <= (50 + 1 )) ”
  &&  “ (1 <= dst) ”
  &&  “ (dst <= (50 + 1 )) ”
  &&  “ (src <> dst) ”
  &&  “ (0 <= k) ”
  &&  “ (k < BallLogCapacity) ”
  &&  “ (BallStorage b0 h0 ) ”
  &&  “ (0 < ((@Znth Z) (src) (h0) (0))) ”
  &&  “ (((@Znth Z) (src) (h0) (0)) <= m) ”
  &&  “ (0 <= ((@Znth Z) (dst) (h0) (0))) ”
  &&  “ (((@Znth Z) (dst) (h0) (0)) < m) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  ((( &( "capacity" ) )) # Int  |-> m)
  **  ((( &( "empty_pole" ) )) # Int  |-> e)
  **  ((( &( "move_count" ) )) # Int  |-> k)
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b0 )
  **  (IntArray.full ( &( "height" ) ) 52 h0 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log0 )))
  (fun '((_ as src), (_ as dst)) (_ : unit) =>
  (EX (b1: (@list (@list Z)))  (h1: (@list Z))  (log1: (@list (@list Z))) ,
  “ (BallStorage b1 h1 ) ”
  &&  “ (h1 = ((@replace_Znth Z) (dst) ((((@Znth Z) (dst) (h0) (0)) + 1 )) (((@replace_Znth Z) (src) ((((@Znth Z) (src) (h0) (0)) - 1 )) (h0))))) ”
  &&  “ (BallStep 50 m ((@cons Z) (src) (((@cons Z) (dst) ((@nil Z))))) (BallStacks (b0) (h0)) (BallStacks (b1) (h1)) ) ”
  &&  “ (((@sublist (@list Z)) (0) (k) (log1)) = ((@sublist (@list Z)) (0) (k) (log0))) ”
  &&  “ (((@Znth (@list Z)) (k) (log1) ((@nil Z))) = ((@cons Z) (src) (((@cons Z) (dst) ((@nil Z)))))) ”
  &&  “ (BallLogIn ((@cons Z) (src) (((@cons Z) (dst) ((@nil Z))))) ((@sublist (@list Z)) (k) ((k + 1 )) (log1)) ) ”
  &&  “ (((@Zlength (@list Z)) (log0)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log0) ((@nil Z))))) = 2)) ”
  &&  “ (((@Zlength (@list Z)) (log1)) = BallLogCapacity) ”
  &&  “ forall (jj : Z), (((0 <= jj) /\ (jj < BallLogCapacity)) -> (((@Zlength Z) (((@Znth (@list Z)) (jj) (log1) ((@nil Z))))) = 2)) ”
  &&  ((( &( "capacity" ) )) # Int  |-> m)
  **  ((( &( "empty_pole" ) )) # Int  |-> e)
  **  ((( &( "move_count" ) )) # Int  |-> (k + 1 ))
  **  (IntArray2.full ( &( "balls" ) ) 52 400 b1 )
  **  (IntArray.full ( &( "height" ) ) 52 h1 )
  **  (IntArray2.full ( &( "moves" ) ) BallLogCapacity 2 log1 )))
  F.
End WithCEnv.
End move_ball.
End Specs.

Module FnPtrSpec.
Module solve_ball_game.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "solve_ball_game" ) ) Specs.solve_ball_game.default.
End WithCEnv.
End solve_ball_game.
Module sort_colors.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "sort_colors" ) ) Specs.sort_colors.default.
End WithCEnv.
End sort_colors.
Module separate_pair.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "separate_pair" ) ) Specs.separate_pair.default.
End WithCEnv.
End separate_pair.
Module move_ball.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "move_ball" ) ) Specs.move_ball.default.
End WithCEnv.
End move_ball.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
