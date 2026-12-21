From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1057 Require Import ballgame_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1057 Require Import ballgame_c_program_spec.
Import ballgame_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1057.ballgame_lib.
Local Open Scope sac_scope.

(*----- Function ball_game -----*)

Definition ball_game_safety_wit_1 :=
forall (n: Z) (m: Z) (current: Z) (next: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 30)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.undef_full current n )
  **  (IntArray.undef_full next n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_safety_wit_2 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (a)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg current 0 i a )
  **  (IntArray.undef_seg current i n )
  **  (IntArray.undef_full next n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_safety_wit_3 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg current 0 i a )
  **  (IntArray.undef_seg current i n )
  **  (IntArray.undef_full next n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_4 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg current 0 i a )
  **  (IntArray.undef_seg current i n )
  **  (IntArray.undef_full next n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_safety_wit_5 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  (IntArray.seg current 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg current (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full next n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition ball_game_safety_wit_6 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  (IntArray.seg current 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg current (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full next n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_7 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  (IntArray.seg current 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg current (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full next n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition ball_game_safety_wit_8 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  (IntArray.seg current 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg current (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.undef_full next n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_9 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (a)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  ((( &( "step" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg current 0 i a )
  **  (IntArray.undef_seg current i n )
  **  (IntArray.undef_full next n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_safety_wit_10 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step < m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.undef_full next n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_safety_wit_11 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = i)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_safety_wit_12 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition ball_game_safety_wit_13 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_14 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition ball_game_safety_wit_15 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_16 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition ball_game_safety_wit_17 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition ball_game_safety_wit_18 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_19 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_20 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ False ”
.

Definition ball_game_safety_wit_21 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_safety_wit_22 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition ball_game_safety_wit_23 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_24 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition ball_game_safety_wit_25 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "right" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_26 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (i - 1 ) a 0) + (Znth 0 a 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ”
) \/
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (i - 1 ) a 0) + (Znth 0 a 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ”
).

Definition ball_game_safety_wit_26_split_goal_1 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (i - 1 ) a 0) + (Znth 0 a 0) ) <= INT_MAX) ”
.

Definition ball_game_safety_wit_26_split_goal_2 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((INT_MIN) <= ((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ”
.

Definition ball_game_safety_wit_27 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ”
) \/
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ”
).

Definition ball_game_safety_wit_27_split_goal_1 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) ) <= INT_MAX) ”
.

Definition ball_game_safety_wit_27_split_goal_2 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((INT_MIN) <= ((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ”
.

Definition ball_game_safety_wit_28 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ”
) \/
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ”
).

Definition ball_game_safety_wit_28_split_goal_1 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) ) <= INT_MAX) ”
.

Definition ball_game_safety_wit_28_split_goal_2 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ ((INT_MIN) <= ((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ”
.

Definition ball_game_safety_wit_29 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z))))) )
  **  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition ball_game_safety_wit_30 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z))))) )
  **  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> 0)
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_31 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg next (i + 1 ) n )
  **  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition ball_game_safety_wit_32 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg next (i + 1 ) n )
  **  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (n - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_33 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg next (i + 1 ) n )
  **  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition ball_game_safety_wit_34 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg next (i + 1 ) n )
  **  (IntArray.full current n a )
  **  ((( &( "right" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "left" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_35 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = i)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_safety_wit_36 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  (IntArray.full current n ((@replace_Znth Z) (i) ((Znth i b 0)) (a)) )
  **  (IntArray.full next n b )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition ball_game_safety_wit_37 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  (IntArray.full current n ((@replace_Znth Z) (i) ((Znth i b 0)) (a)) )
  **  (IntArray.full next n b )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_38 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.full next n b )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition ball_game_safety_wit_39 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.full next n b )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition ball_game_safety_wit_40 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step >= m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.undef_full next n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition ball_game_entail_wit_1 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 30)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  (IntArray.undef_full current n )
  **  (IntArray.undef_full next n )
|--
  EX (a: (@list Z))  (i: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k)))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg current 0 i a )
  **  (IntArray.undef_seg current i n )
  **  (IntArray.undef_full next n )
) \/
(
forall (n: Z) (m: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 30)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((@nil Z)) (0)) = (BallCount (n) (0) (k)))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition ball_game_entail_wit_1_split_goal_1 :=
forall (n: Z) (m: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 30)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((@nil Z)) (0)) = (BallCount (n) (0) (k))))
.

Definition ball_game_entail_wit_1_split_goal_2 :=
forall (n: Z) (m: Z)  (PreH1 : (3 <= n)) (PreH2 : (n <= 30)) (PreH3 : (1 <= m)) (PreH4 : (m <= 30)),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition ball_game_entail_wit_2_1 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  (IntArray.seg current 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (1) ((@nil Z))))) )
  **  (IntArray.undef_seg current (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  (IntArray.undef_full next n )
|--
  EX (a_2: (@list Z))  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = i_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i_2)) -> (((@Znth Z) (k) (a_2) (0)) = (BallCount (n) (0) (k)))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.seg current 0 i_2 a_2 )
  **  (IntArray.undef_seg current i_2 n )
  **  (IntArray.undef_full next n )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (a) (((@cons Z) (1) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = i)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (((@app Z) (a) (((@cons Z) (1) ((@nil Z)))))) (0)) = (BallCount (n) (0) (k)))) ”
  &&  emp
).

Definition ball_game_entail_wit_2_1_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (a) (((@cons Z) (1) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = i)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (((@app Z) (a) (((@cons Z) (1) ((@nil Z)))))) (0)) = (BallCount (n) (0) (k))))
.

Definition ball_game_entail_wit_2_2 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  (IntArray.seg current 0 (i + 1 ) ((@app Z) (a) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg current (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  (IntArray.undef_full next n )
|--
  EX (a_2: (@list Z))  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = i_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i_2)) -> (((@Znth Z) (k) (a_2) (0)) = (BallCount (n) (0) (k)))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.seg current 0 i_2 a_2 )
  **  (IntArray.undef_seg current i_2 n )
  **  (IntArray.undef_full next n )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (a) (((@cons Z) (0) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = i)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (((@app Z) (a) (((@cons Z) (0) ((@nil Z)))))) (0)) = (BallCount (n) (0) (k)))) ”
  &&  emp
).

Definition ball_game_entail_wit_2_2_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (a) (((@cons Z) (0) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = i)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (((@app Z) (a) (((@cons Z) (0) ((@nil Z)))))) (0)) = (BallCount (n) (0) (k))))
.

Definition ball_game_entail_wit_3 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength Z) (a)) = i)) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  ((( &( "step" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg current 0 i a )
  **  (IntArray.undef_seg current i n )
  **  (IntArray.undef_full next n )
|--
  EX (a_2: (@list Z))  (step: Z)  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= m) ”
  &&  “ (i_2 = n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a_2) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a_2) (0)))) /\ (((@Znth Z) (k) (a_2) (0)) <= (2^step)))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full current n a_2 )
  **  (IntArray.undef_full next n )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (a)) = (i - 0 ))) (PreH2 : (i >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^0)))) ”
  &&  emp
).

Definition ball_game_entail_wit_3_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (i: Z)  (PreH1 : (((@Zlength Z) (a)) = (i - 0 ))) (PreH2 : (i >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^0))))
.

Definition ball_game_entail_wit_4 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step < m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  (IntArray.full current n a )
  **  (IntArray.undef_full next n )
|--
  EX (a_2: (@list Z))  (b: (@list Z))  (step_2: Z)  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step_2) ”
  &&  “ (step_2 < m) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a_2) (0)) = (BallCount (n) (step_2) (k))) /\ (0 <= ((@Znth Z) (k) (a_2) (0)))) /\ (((@Znth Z) (k) (a_2) (0)) <= (2^step_2)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i_2)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step_2 + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step_2 + 1 ))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full current n a_2 )
  **  (IntArray.seg next 0 i_2 b )
  **  (IntArray.undef_seg next i_2 n )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step < m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((((@Znth Z) (k) ((@nil Z)) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) ((@nil Z)) (0)))) /\ (((@Znth Z) (k) ((@nil Z)) (0)) <= (2^(step + 1 ))))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition ball_game_entail_wit_4_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step < m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((((@Znth Z) (k) ((@nil Z)) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) ((@nil Z)) (0)))) /\ (((@Znth Z) (k) ((@nil Z)) (0)) <= (2^(step + 1 )))))
.

Definition ball_game_entail_wit_4_split_goal_2 :=
forall (n: Z) (m: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step < m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition ball_game_entail_wit_5_1 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z))))) )
  **  (IntArray.full current n a )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (step_2: Z)  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step_2) ”
  &&  “ (step_2 < m) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (((@Zlength Z) (b_2)) = i_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a_2) (0)) = (BallCount (n) (step_2) (k))) /\ (0 <= ((@Znth Z) (k) (a_2) (0)))) /\ (((@Znth Z) (k) (a_2) (0)) <= (2^step_2)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i_2)) -> (((((@Znth Z) (k) (b_2) (0)) = (BallCount (n) ((step_2 + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b_2) (0)))) /\ (((@Znth Z) (k) (b_2) (0)) <= (2^(step_2 + 1 ))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full current n a_2 )
  **  (IntArray.seg next 0 i_2 b_2 )
  **  (IntArray.undef_seg next i_2 n )
) \/
(
forall (n: Z) (m: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i = (n - 1 ))) (PreH3 : (i <> 0)) (PreH4 : (i < n)) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (0 <= step)) (PreH10 : (step < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (b)) = i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z)))))) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z)))))) (0)) <= (2^(step + 1 ))))) ”
  &&  (IntArray.undef_seg next (i + 1 ) n )
).

Definition ball_game_entail_wit_5_1_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i = (n - 1 ))) (PreH3 : (i <> 0)) (PreH4 : (i < n)) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (0 <= step)) (PreH10 : (step < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (b)) = i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z)))))) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z)))))) (0)) <= (2^(step + 1 )))))
.

Definition ball_game_entail_wit_5_1_split_goal_spatial :=
forall (n: Z) (m: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth 0 a 0) )) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i = (n - 1 ))) (PreH3 : (i <> 0)) (PreH4 : (i < n)) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (0 <= step)) (PreH10 : (step < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (b)) = i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  TT && emp 
|--
  (IntArray.undef_seg next (i + 1 ) n )
.

Definition ball_game_entail_wit_5_2 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg next (i + 1 ) n )
  **  (IntArray.full current n a )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (step_2: Z)  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step_2) ”
  &&  “ (step_2 < m) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (((@Zlength Z) (b_2)) = i_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a_2) (0)) = (BallCount (n) (step_2) (k))) /\ (0 <= ((@Znth Z) (k) (a_2) (0)))) /\ (((@Znth Z) (k) (a_2) (0)) <= (2^step_2)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i_2)) -> (((((@Znth Z) (k) (b_2) (0)) = (BallCount (n) ((step_2 + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b_2) (0)))) /\ (((@Znth Z) (k) (b_2) (0)) <= (2^(step_2 + 1 ))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full current n a_2 )
  **  (IntArray.seg next 0 i_2 b_2 )
  **  (IntArray.undef_seg next i_2 n )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i <> (n - 1 ))) (PreH3 : (i = 0)) (PreH4 : (i < n)) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (0 <= step)) (PreH10 : (step < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (b)) = i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)) <= (2^(step + 1 ))))) ”
  &&  emp
).

Definition ball_game_entail_wit_5_2_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i <> (n - 1 ))) (PreH3 : (i = 0)) (PreH4 : (i < n)) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (0 <= step)) (PreH10 : (step < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (b)) = i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (n - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)) <= (2^(step + 1 )))))
.

Definition ball_game_entail_wit_5_3 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.seg next 0 (i + 1 ) ((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))) )
  **  (IntArray.undef_seg next (i + 1 ) n )
  **  (IntArray.full current n a )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (step_2: Z)  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step_2) ”
  &&  “ (step_2 < m) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (((@Zlength Z) (b_2)) = i_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a_2) (0)) = (BallCount (n) (step_2) (k))) /\ (0 <= ((@Znth Z) (k) (a_2) (0)))) /\ (((@Znth Z) (k) (a_2) (0)) <= (2^step_2)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i_2)) -> (((((@Znth Z) (k) (b_2) (0)) = (BallCount (n) ((step_2 + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b_2) (0)))) /\ (((@Znth Z) (k) (b_2) (0)) <= (2^(step_2 + 1 ))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full current n a_2 )
  **  (IntArray.seg next 0 i_2 b_2 )
  **  (IntArray.undef_seg next i_2 n )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i <> (n - 1 ))) (PreH3 : (i <> 0)) (PreH4 : (i < n)) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (0 <= step)) (PreH10 : (step < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (b)) = i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)) <= (2^(step + 1 ))))) ”
  &&  emp
).

Definition ball_game_entail_wit_5_3_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z))))))) = ((i + 1 ) - 0 ))) (PreH2 : (i <> (n - 1 ))) (PreH3 : (i <> 0)) (PreH4 : (i < n)) (PreH5 : (3 <= n)) (PreH6 : (n <= 30)) (PreH7 : (1 <= m)) (PreH8 : (m <= 30)) (PreH9 : (0 <= step)) (PreH10 : (step < m)) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Z) (a)) = n)) (PreH14 : (((@Zlength Z) (b)) = i)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)))) /\ (((@Znth Z) (k) (((@app Z) (b) (((@cons Z) (((Znth (i - 1 ) a 0) + (Znth (i + 1 ) a 0) )) ((@nil Z)))))) (0)) <= (2^(step + 1 )))))
.

Definition ball_game_entail_wit_6 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = i)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (step_2: Z)  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step_2) ”
  &&  “ (step_2 < m) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (((@Zlength Z) (b_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b_2) (0)) = (BallCount (n) ((step_2 + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b_2) (0)))) /\ (((@Znth Z) (k) (b_2) (0)) <= (2^(step_2 + 1 ))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i_2)) -> (((@Znth Z) (k) (a_2) (0)) = ((@Znth Z) (k) (b_2) (0)))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full current n a_2 )
  **  (IntArray.full next n b_2 )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (b)) = (i - 0 ))) (PreH2 : (i >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  emp
).

Definition ball_game_entail_wit_6_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (b)) = (i - 0 ))) (PreH2 : (i >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))
.

Definition ball_game_entail_wit_6_split_goal_2 :=
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (b)) = (i - 0 ))) (PreH2 : (i >= n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = i)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))
.

Definition ball_game_entail_wit_7 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  (IntArray.full current n ((@replace_Znth Z) (i) ((Znth i b 0)) (a)) )
  **  (IntArray.full next n b )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  EX (a_2: (@list Z))  (b_2: (@list Z))  (step_2: Z)  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step_2) ”
  &&  “ (step_2 < m) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ (((@Zlength Z) (b_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b_2) (0)) = (BallCount (n) ((step_2 + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b_2) (0)))) /\ (((@Znth Z) (k) (b_2) (0)) <= (2^(step_2 + 1 ))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i_2)) -> (((@Znth Z) (k) (a_2) (0)) = ((@Znth Z) (k) (b_2) (0)))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full current n a_2 )
  **  (IntArray.full next n b_2 )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth i b 0)) (a)))) = n)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (((@replace_Znth Z) (i) ((Znth i b 0)) (a))) (0)) = ((@Znth Z) (k) (b) (0)))) ”
  &&  emp
).

Definition ball_game_entail_wit_7_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (i) ((Znth i b 0)) (a)))) = n)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= step)) (PreH8 : (step < m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (((@Zlength Z) (a)) = n)) (PreH12 : (((@Zlength Z) (b)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  forall (k : Z), (((0 <= k) /\ (k < (i + 1 ))) -> (((@Znth Z) (k) (((@replace_Znth Z) (i) ((Znth i b 0)) (a))) (0)) = ((@Znth Z) (k) (b) (0))))
.

Definition ball_game_entail_wit_8 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> (step + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full current n a )
  **  (IntArray.full next n b )
|--
  EX (a_2: (@list Z))  (step_2: Z)  (i_2: Z) ,
  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step_2) ”
  &&  “ (step_2 <= m) ”
  &&  “ (i_2 = n) ”
  &&  “ (((@Zlength Z) (a_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a_2) (0)) = (BallCount (n) (step_2) (k))) /\ (0 <= ((@Znth Z) (k) (a_2) (0)))) /\ (((@Znth Z) (k) (a_2) (0)) <= (2^step_2)))) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "current" ) )) # Ptr  |-> current)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "step" ) )) # Int  |-> step_2)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full current n a_2 )
  **  (IntArray.undef_full next n )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^(step + 1 ))))) ”
  &&  emp
).

Definition ball_game_entail_wit_8_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^(step + 1 )))))
.

Definition ball_game_return_wit_1 :=
(
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step >= m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  (IntArray.full current n a )
  **  (IntArray.undef_full next n )
|--
  EX (a_2: (@list Z)) ,
  “ ((Znth 0 a 0) = (BallCount (n) (m) (0))) ”
  &&  (IntArray.full current n a_2 )
  **  (IntArray.undef_full next n )
) \/
(
forall (n: Z) (m: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step >= m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  TT && emp 
|--
  “ ((Znth 0 a 0) = (BallCount (n) (m) (0))) ”
  &&  emp
).

Definition ball_game_return_wit_1_split_goal_1 :=
forall (n: Z) (m: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step >= m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  ((Znth 0 a 0) = (BallCount (n) (m) (0)))
.

Definition ball_game_partial_solve_wit_1 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  (IntArray.seg current 0 i a )
  **  (IntArray.undef_seg current i n )
  **  (IntArray.undef_full next n )
|--
  “ (i = 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k)))) ”
  &&  (((current + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg current (i + 1 ) n )
  **  (IntArray.seg current 0 i a )
  **  (IntArray.undef_full next n )
.

Definition ball_game_partial_solve_wit_2 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (i: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (3 <= n)) (PreH4 : (n <= 30)) (PreH5 : (1 <= m)) (PreH6 : (m <= 30)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (((@Zlength Z) (a)) = i)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k))))),
  (IntArray.seg current 0 i a )
  **  (IntArray.undef_seg current i n )
  **  (IntArray.undef_full next n )
|--
  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = (BallCount (n) (0) (k)))) ”
  &&  (((current + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg current (i + 1 ) n )
  **  (IntArray.seg current 0 i a )
  **  (IntArray.undef_full next n )
.

Definition ball_game_partial_solve_wit_3 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i = (n - 1 )) ”
  &&  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((current + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) a 0))
  **  (IntArray.missing_i current (i - 1 ) 0 n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
.

Definition ball_game_partial_solve_wit_4 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i = (n - 1 )) ”
  &&  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((current + (0 * sizeof(INT)))) # Int  |-> (Znth 0 a 0))
  **  (IntArray.missing_i current 0 0 n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
.

Definition ball_game_partial_solve_wit_5 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i = (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i = (n - 1 )) ”
  &&  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((next + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
.

Definition ball_game_partial_solve_wit_6 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i <> (n - 1 )) ”
  &&  “ (i = 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((current + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) a 0))
  **  (IntArray.missing_i current (n - 1 ) 0 n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
.

Definition ball_game_partial_solve_wit_7 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i <> (n - 1 )) ”
  &&  “ (i = 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((current + ((i + 1 ) * sizeof(INT)))) # Int  |-> (Znth (i + 1 ) a 0))
  **  (IntArray.missing_i current (i + 1 ) 0 n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
.

Definition ball_game_partial_solve_wit_8 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i = 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i <> (n - 1 )) ”
  &&  “ (i = 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((next + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg next (i + 1 ) n )
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
.

Definition ball_game_partial_solve_wit_9 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i <> (n - 1 )) ”
  &&  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((current + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) a 0))
  **  (IntArray.missing_i current (i - 1 ) 0 n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
.

Definition ball_game_partial_solve_wit_10 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i <> (n - 1 )) ”
  &&  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((current + ((i + 1 ) * sizeof(INT)))) # Int  |-> (Znth (i + 1 ) a 0))
  **  (IntArray.missing_i current (i + 1 ) 0 n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
.

Definition ball_game_partial_solve_wit_11 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i <> (n - 1 ))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (3 <= n)) (PreH5 : (n <= 30)) (PreH6 : (1 <= m)) (PreH7 : (m <= 30)) (PreH8 : (0 <= step)) (PreH9 : (step < m)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (((@Zlength Z) (a)) = n)) (PreH13 : (((@Zlength Z) (b)) = i)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))),
  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
  **  (IntArray.undef_seg next i n )
|--
  “ (i <> (n - 1 )) ”
  &&  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = i) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  (((next + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg next (i + 1 ) n )
  **  (IntArray.full current n a )
  **  (IntArray.seg next 0 i b )
.

Definition ball_game_partial_solve_wit_12 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  (IntArray.full current n a )
  **  (IntArray.full next n b )
|--
  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0)))) ”
  &&  (((next + (i * sizeof(INT)))) # Int  |-> (Znth i b 0))
  **  (IntArray.missing_i next i 0 n b )
  **  (IntArray.full current n a )
.

Definition ball_game_partial_solve_wit_13 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (b: (@list Z)) (step: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step < m)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Z) (a)) = n)) (PreH11 : (((@Zlength Z) (b)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 )))))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0))))),
  (IntArray.full next n b )
  **  (IntArray.full current n a )
|--
  “ (i < n) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step < m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ (((@Zlength Z) (b)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (b) (0)) = (BallCount (n) ((step + 1 )) (k))) /\ (0 <= ((@Znth Z) (k) (b) (0)))) /\ (((@Znth Z) (k) (b) (0)) <= (2^(step + 1 ))))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < i)) -> (((@Znth Z) (k) (a) (0)) = ((@Znth Z) (k) (b) (0)))) ”
  &&  (((current + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i current i 0 n a )
  **  (IntArray.full next n b )
.

Definition ball_game_partial_solve_wit_14 :=
forall (n: Z) (m: Z) (current: Z) (next: Z) (a: (@list Z)) (step: Z) (i: Z)  (PreH1 : (step >= m)) (PreH2 : (3 <= n)) (PreH3 : (n <= 30)) (PreH4 : (1 <= m)) (PreH5 : (m <= 30)) (PreH6 : (0 <= step)) (PreH7 : (step <= m)) (PreH8 : (i = n)) (PreH9 : (((@Zlength Z) (a)) = n)) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step))))),
  (IntArray.full current n a )
  **  (IntArray.undef_full next n )
|--
  “ (step >= m) ”
  &&  “ (3 <= n) ”
  &&  “ (n <= 30) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 30) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= m) ”
  &&  “ (i = n) ”
  &&  “ (((@Zlength Z) (a)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> (((((@Znth Z) (k) (a) (0)) = (BallCount (n) (step) (k))) /\ (0 <= ((@Znth Z) (k) (a) (0)))) /\ (((@Znth Z) (k) (a) (0)) <= (2^step)))) ”
  &&  (((current + (0 * sizeof(INT)))) # Int  |-> (Znth 0 a 0))
  **  (IntArray.missing_i current 0 0 n a )
  **  (IntArray.undef_full next n )
.

Module Type VC_Correct.


Axiom proof_of_ball_game_safety_wit_1 : ball_game_safety_wit_1.
Axiom proof_of_ball_game_safety_wit_2 : ball_game_safety_wit_2.
Axiom proof_of_ball_game_safety_wit_3 : ball_game_safety_wit_3.
Axiom proof_of_ball_game_safety_wit_4 : ball_game_safety_wit_4.
Axiom proof_of_ball_game_safety_wit_5 : ball_game_safety_wit_5.
Axiom proof_of_ball_game_safety_wit_6 : ball_game_safety_wit_6.
Axiom proof_of_ball_game_safety_wit_7 : ball_game_safety_wit_7.
Axiom proof_of_ball_game_safety_wit_8 : ball_game_safety_wit_8.
Axiom proof_of_ball_game_safety_wit_9 : ball_game_safety_wit_9.
Axiom proof_of_ball_game_safety_wit_10 : ball_game_safety_wit_10.
Axiom proof_of_ball_game_safety_wit_11 : ball_game_safety_wit_11.
Axiom proof_of_ball_game_safety_wit_12 : ball_game_safety_wit_12.
Axiom proof_of_ball_game_safety_wit_13 : ball_game_safety_wit_13.
Axiom proof_of_ball_game_safety_wit_14 : ball_game_safety_wit_14.
Axiom proof_of_ball_game_safety_wit_15 : ball_game_safety_wit_15.
Axiom proof_of_ball_game_safety_wit_16 : ball_game_safety_wit_16.
Axiom proof_of_ball_game_safety_wit_17 : ball_game_safety_wit_17.
Axiom proof_of_ball_game_safety_wit_18 : ball_game_safety_wit_18.
Axiom proof_of_ball_game_safety_wit_19 : ball_game_safety_wit_19.
Axiom proof_of_ball_game_safety_wit_20 : ball_game_safety_wit_20.
Axiom proof_of_ball_game_safety_wit_21 : ball_game_safety_wit_21.
Axiom proof_of_ball_game_safety_wit_22 : ball_game_safety_wit_22.
Axiom proof_of_ball_game_safety_wit_23 : ball_game_safety_wit_23.
Axiom proof_of_ball_game_safety_wit_24 : ball_game_safety_wit_24.
Axiom proof_of_ball_game_safety_wit_25 : ball_game_safety_wit_25.
Axiom proof_of_ball_game_safety_wit_26 : ball_game_safety_wit_26.
Axiom proof_of_ball_game_safety_wit_27 : ball_game_safety_wit_27.
Axiom proof_of_ball_game_safety_wit_28 : ball_game_safety_wit_28.
Axiom proof_of_ball_game_safety_wit_29 : ball_game_safety_wit_29.
Axiom proof_of_ball_game_safety_wit_30 : ball_game_safety_wit_30.
Axiom proof_of_ball_game_safety_wit_31 : ball_game_safety_wit_31.
Axiom proof_of_ball_game_safety_wit_32 : ball_game_safety_wit_32.
Axiom proof_of_ball_game_safety_wit_33 : ball_game_safety_wit_33.
Axiom proof_of_ball_game_safety_wit_34 : ball_game_safety_wit_34.
Axiom proof_of_ball_game_safety_wit_35 : ball_game_safety_wit_35.
Axiom proof_of_ball_game_safety_wit_36 : ball_game_safety_wit_36.
Axiom proof_of_ball_game_safety_wit_37 : ball_game_safety_wit_37.
Axiom proof_of_ball_game_safety_wit_38 : ball_game_safety_wit_38.
Axiom proof_of_ball_game_safety_wit_39 : ball_game_safety_wit_39.
Axiom proof_of_ball_game_safety_wit_40 : ball_game_safety_wit_40.
Axiom proof_of_ball_game_entail_wit_1 : ball_game_entail_wit_1.
Axiom proof_of_ball_game_entail_wit_2_1 : ball_game_entail_wit_2_1.
Axiom proof_of_ball_game_entail_wit_2_2 : ball_game_entail_wit_2_2.
Axiom proof_of_ball_game_entail_wit_3 : ball_game_entail_wit_3.
Axiom proof_of_ball_game_entail_wit_4 : ball_game_entail_wit_4.
Axiom proof_of_ball_game_entail_wit_5_1 : ball_game_entail_wit_5_1.
Axiom proof_of_ball_game_entail_wit_5_2 : ball_game_entail_wit_5_2.
Axiom proof_of_ball_game_entail_wit_5_3 : ball_game_entail_wit_5_3.
Axiom proof_of_ball_game_entail_wit_6 : ball_game_entail_wit_6.
Axiom proof_of_ball_game_entail_wit_7 : ball_game_entail_wit_7.
Axiom proof_of_ball_game_entail_wit_8 : ball_game_entail_wit_8.
Axiom proof_of_ball_game_return_wit_1 : ball_game_return_wit_1.
Axiom proof_of_ball_game_partial_solve_wit_1 : ball_game_partial_solve_wit_1.
Axiom proof_of_ball_game_partial_solve_wit_2 : ball_game_partial_solve_wit_2.
Axiom proof_of_ball_game_partial_solve_wit_3 : ball_game_partial_solve_wit_3.
Axiom proof_of_ball_game_partial_solve_wit_4 : ball_game_partial_solve_wit_4.
Axiom proof_of_ball_game_partial_solve_wit_5 : ball_game_partial_solve_wit_5.
Axiom proof_of_ball_game_partial_solve_wit_6 : ball_game_partial_solve_wit_6.
Axiom proof_of_ball_game_partial_solve_wit_7 : ball_game_partial_solve_wit_7.
Axiom proof_of_ball_game_partial_solve_wit_8 : ball_game_partial_solve_wit_8.
Axiom proof_of_ball_game_partial_solve_wit_9 : ball_game_partial_solve_wit_9.
Axiom proof_of_ball_game_partial_solve_wit_10 : ball_game_partial_solve_wit_10.
Axiom proof_of_ball_game_partial_solve_wit_11 : ball_game_partial_solve_wit_11.
Axiom proof_of_ball_game_partial_solve_wit_12 : ball_game_partial_solve_wit_12.
Axiom proof_of_ball_game_partial_solve_wit_13 : ball_game_partial_solve_wit_13.
Axiom proof_of_ball_game_partial_solve_wit_14 : ball_game_partial_solve_wit_14.

End VC_Correct.
